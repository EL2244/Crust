import IncrementalProofs.RunFamilies
/-! From a tight fragment whose prescribed messages answer queries, to the data of the stack (padding, hashing). -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs
open Frag

/-- the generator: the query (and encoding) of each message as a function of the coins only -/
inductive QT (A Qy : Type) : Type 1
  | done : QT A Qy
  | q (M : Type) (e : M ↪ A) (Q : Qy) (next : QT A Qy) : QT A Qy
  | coin (C : Type) (k : C → QT A Qy) : QT A Qy

variable {A Qy : Type}
inductive Fits (wf : Qy → Prop) (an : Qy → A) : Frag Unit → QT A Qy → Prop
  | ret : Fits wf an (ret ()) .done
  | msg (M : Type) (k : M → Frag Unit) (e : M ↪ A) (Q nx) (m : M) : wf Q → e m = an Q →
      Fits wf an (k m) nx → Fits wf an (msg M k) (.q M e Q nx)
  | coin (C : Type) [Fintype C] [Nonempty C] (k : C → Frag Unit) (k') :
      (∀ c, Fits wf an (k c) (k' c)) → Fits wf an (coin C k) (.coin C k')

/-- one query Q and one injective linear map e serve every start i: the message is the answer to Q -/
def QCls (K : Type) [Field K] [AddCommGroup A] [Module K A] {I : Type} (wf : Qy → Prop) (an : I → Qy → A)
    (M : Type) (m : I → M) : Prop :=
  ∃ (_ : AddCommGroup M) (_ : Module K M) (_ : MsgSpace K M) (e : M →ₗ[K] A) (Q : Qy),
    Function.Injective e ∧ wf Q ∧ ∀ i, e (m i) = an i Q
theorem fam_fits {K : Type} [Field K] [AddCommGroup A] [Module K A] {I : Type} {wf} {an : I → Qy → A}
    {f : I → Frag Unit} (h : Fam (QCls K wf an) (fun _ => True) f) : ∃ qt, ∀ i, Fits wf (an i) (f i) qt := by
  induction h with
  | ret a _ => exact ⟨.done, fun _ => .ret⟩
  | msg M k m h _ ih =>
    obtain ⟨_, _, _, e, Q, h0, h1, h2⟩ := h
    obtain ⟨nx, h3⟩ := ih
    exact ⟨.q M ⟨e, h0⟩ Q nx, fun i => .msg M _ ⟨e, h0⟩ Q nx (m i) h1 (h2 i) (h3 i)⟩
  | coin C k _ ih =>
    choose k' h using ih
    exact ⟨.coin C k', fun i => .coin C _ k' fun c => h c i⟩

/-- padding: empty query, no coin, V checks -/
noncomputable def pad (pd : Qy) (a0 : A) : ℕ → Prot A Qy
  | 0 => .acc
  | n+1 => .msg pd fun a => if a = a0 then pad pd a0 n else .rej
noncomputable def zip (pd : Qy) (a0 : A) : Frag Unit → QT A Qy → ℕ → Prot A Qy
  | .ret _, _, n => pad pd a0 n
  | .msg M k, .q M' e Q nx, n => if h : M' = M then .msg Q fun a =>
      if h' : ∃ m, e m = a then zip pd a0 (k (cast h h'.choose)) nx (n-1) else .rej else .rej
  | @Frag.coin _ C i j k, .coin C' k', n => if h : C = C' then
      @Prot.coin _ _ C i j fun c => zip pd a0 (k c) (k' (cast h c)) n else .rej
  | _, _, _ => .rej

variable {ε : ℝ} {pd : Qy} {a0 : A} {wf : Qy → Prop} {an : Qy → A}
theorem zip_dm : ∀ (f : Frag Unit) qt n, Dm ε (fun _ => ¬ True) f →
    Dm ε (fun _ => ¬ True) (zip pd a0 f qt n).fr
  | .ret _, _, _, h => absurd trivial h
  | .rej, _, _, _ => by simp [zip, Prot.fr]
  | .msg M k, .done, _, _ => by simp [zip, Prot.fr]
  | .msg M k, .coin _ _, _, _ => by simp [zip, Prot.fr]
  | .msg M k, .q M' e Q nx, n, h => by
      rw [zip]; split
      · intro a; dsimp only; split
        · exact zip_dm _ _ _ (h _)
        · trivial
      · trivial
  | @Frag.coin _ C i j k, .done, _, _ => by simp [zip, Prot.fr]
  | @Frag.coin _ C i j k, .q _ _ _ _, _, _ => by simp [zip, Prot.fr]
  | @Frag.coin _ C i j k, .coin C' k', n, h => by
      rw [zip]; split
      · exact dm_coin_of_bad _ h fun c hc => zip_dm _ _ _ (not_not.1 hc)
      · trivial
theorem pad_le (κ) : ∀ n, (pad pd a0 n).CoinLe κ
  | 0 => trivial
  | n+1 => fun a => by
      dsimp only; split
      · exact pad_le κ n
      · trivial
theorem zip_le : ∀ (f : Frag Unit) qt n a κ, Cnt f a κ → (zip pd a0 f qt n).CoinLe κ
  | .ret _, _, _, _, _, _ => by rw [zip]; exact pad_le _ _
  | .rej, _, _, _, _, _ => by simp [zip, Prot.CoinLe]
  | .msg M k, .done, _, _, _, _ => by simp [zip, Prot.CoinLe]
  | .msg M k, .coin _ _, _, _, _, _ => by simp [zip, Prot.CoinLe]
  | .msg M k, .q M' e Q nx, n, _, _, h => by
      rw [zip]; split
      · intro a; dsimp only; split
        · exact zip_le _ _ _ _ _ (h.2 _)
        · trivial
      · trivial
  | @Frag.coin _ C i j k, .done, _, _, _, _ => by simp [zip, Prot.CoinLe]
  | @Frag.coin _ C i j k, .q _ _ _ _, _, _, _, _ => by simp [zip, Prot.CoinLe]
  | @Frag.coin _ C i j k, .coin C' k', n, _, 0, h => absurd h.1 (lt_irrefl _)
  | @Frag.coin _ C i j k, .coin C' k', n, _, κ+1, h => by
      rw [zip]; split
      · exact fun c => zip_le _ _ _ _ _ (h.2 c)
      · trivial
theorem Fits.not_dm (hε : ε < 1) {f qt} (h : Fits wf an f qt) : ¬ Dm ε (fun _ => ¬ True) f := by
  induction h with
  | ret => exact fun h => h trivial
  | msg M k e Q nx m _ _ _ ih => exact fun h => ih (h m)
  | coin C k k' _ ih => intro h; have := dm_coin.1 h; rw [dens_true ih] at this; linarith
theorem pad_ok (h1 : wf pd) (h2 : an pd = a0) : ∀ n,
    Ok ε (fun _ => True) (fun _ => ¬ True) (pad pd a0 n).fr ∧ (pad pd a0 n).Follows ε wf an n
  | 0 => ⟨trivial, rfl⟩
  | n+1 => by
      have := pad_ok h1 h2 n
      refine ⟨⟨a0, by simpa using this.1, fun a ha => by simp [ha, Prot.fr]⟩, h1, ?_⟩
      simpa [h2] using this
theorem zip_ok (hε : ε < 1) (h1 : wf pd) (h2 : an pd = a0) {f qt} (h : Fits wf an f qt) : ∀ n κ,
    Ok ε (fun _ => True) (fun _ => ¬ True) f → Cnt f n κ →
    Ok ε (fun _ => True) (fun _ => ¬ True) (zip pd a0 f qt n).fr ∧
      (zip pd a0 f qt n).Follows ε wf an n := by
  induction h with
  | ret => intro n _ _ _; rw [zip]; exact pad_ok h1 h2 n
  | msg M k e Q nx m hw hm hf ih =>
    rintro (_ | n) κ ⟨m0, g1, g2⟩ hc
    · exact absurd hc.1 (lt_irrefl _)
    obtain rfl : m = m0 := by_contra fun x => hf.not_dm hε (g2 m x)
    have := ih n κ g1 (hc.2 m)
    have hx : ∃ m', e m' = an Q := ⟨m, hm⟩
    have e1 : hx.choose = m := e.injective (hx.choose_spec.trans hm.symm)
    rw [zip, dif_pos rfl]
    have e2 : (if h' : ∃ m, e m = an Q then zip pd a0 (k (cast rfl h'.choose)) nx (n+1-1) else .rej)
        = zip pd a0 (k m) nx n := by rw [dif_pos hx, e1]; rfl
    refine ⟨⟨an Q, ?_, fun a ha => ?_⟩, hw, ?_⟩
    · dsimp only; rw [e2]; exact this.1
    · dsimp only; split
      · rename_i h'
        refine zip_dm _ _ _ (g2 _ fun x => ha ?_)
        rw [← h'.choose_spec, ← hm]; exact congrArg e x
      · trivial
    · dsimp only; rw [e2]; exact this
  | coin C k k' _ ih =>
    intro n κ g hc
    rw [zip, dif_pos rfl]
    have : ∀ c, _ := fun c => ih c n _ (g c) (hc.2 c)
    refine ⟨fun c => (this c).1, ?_⟩
    cases n <;> exact fun c => (this c).2

/-- query syntax at one level bound l = J (free of F) -/
structure QSyn (Qy A : Type) where
  emp : Qy
  split : ℕ → ℕ → Qy → Qy
  comb : ℕ → Qy → List A → A
  pd : Qy → Qy
  a0 : A
/-- the combination rule for answers, tightness and the query form, for one F and one level bound J; qt is ANY generator that fits -/
structure Lvl {Qy A : Type} (G : QSyn Qy A) {Cf : Type} (ε : ℝ) (L : ℕ) (F : Cf → Cf) (J : ℕ)
    (R : ℕ → ℕ) where
  wf : ℕ → Qy → Prop
  ans : ℕ → Cf → Qy → A
  fr : ℕ → Cf → Qy → Cf → A → Frag Unit
  qt : ℕ → Qy → QT A Qy
  wf_emp : wf J G.emp
  wf_split : ∀ j d Q, wf (j+1) Q → d < L → wf j (G.split j d Q)
  combAns : ∀ j c Q, wf (j+1) Q → G.comb j Q ((List.range L).map fun d =>
    ans j (F^[d * L ^ j] c) (G.split j d Q)) = ans (j+1) c Q
  pd_ok : ∀ j c Q, wf j Q → wf j (G.pd Q) ∧ ans j c (G.pd Q) = G.a0
  tight : ∀ j c Q c' y, wf (j+1) Q →
    TightAt ε (fr j c Q c' y) (c' = F^[L ^ (j+1)] c ∧ y = ans (j+1) c Q) fun _ => True
  cnt : ∀ j c Q c' y, wf (j+1) Q → Cnt (fr j c Q c' y) (R j) (2 * R j)
  fits : ∀ j c Q, wf (j+1) Q →
    Fits (wf (j+1)) (ans (j+1) c) (fr j c Q (F^[L ^ (j+1)] c) (ans (j+1) c Q)) (qt j Q)

def QT.map {A' Qy' : Type} (a : A ↪ A') (g : Qy → Qy') : QT A Qy → QT A' Qy'
  | .done => .done
  | .q M e Q nx => .q M (e.trans a) (g Q) (nx.map a g)
  | .coin C k => .coin C fun c => (k c).map a g
theorem Fits.map {A' Qy' : Type} (a : A ↪ A') (g : Qy → Qy') {wf' an'} (h1 : ∀ Q, wf Q → wf' (g Q))
    (h2 : ∀ Q, an' (g Q) = a (an Q)) {f qt} (h : Fits wf an f qt) : Fits wf' an' f (qt.map a g) := by
  induction h with
  | ret => exact .ret
  | msg M k e Q nx m hw hm _ ih => exact .msg M k _ _ _ m (h1 _ hw) (by rw [h2, ← hm]; rfl) ih
  | coin C k k' _ ih => exact .coin C k _ ih

section
variable {Fi Cf : Type} {Qy A : ℕ → Type} (G : ∀ J, QSyn (Qy J) (A J)) {L : ℕ} {F : Fi → Cf → Cf}
  {R : ℕ → ℕ → ℕ}
/-- objects of level bound J sit in coordinate J, the others hold fixed values -/
def inA (J : ℕ) : A J ↪ ∀ J, A J := ⟨Function.update (fun J => (G J).a0) J, Function.update_injective _ _⟩
def inQ (J : ℕ) (Q : Qy J) : ∀ J, Qy J := Function.update (fun J => (G J).emp) J Q
variable {G} (Λ : ∀ φ J, Lvl (G J) ε L (F φ) J (R J))
def wfG (φ : Fi) (J j : ℕ) (Q : ∀ J, Qy J) : Prop := (Λ φ J).wf j (Q J) ∧ Q = inQ G J (Q J)
theorem wfG_in {φ J j Q} (h : (Λ φ J).wf j Q) : wfG Λ φ J j (inQ G J Q) := by simpa [wfG, inQ] using h
noncomputable def protG (X : Stm Fi Cf (∀ J, Qy J) (∀ J, A J)) : Prot (∀ J, A J) (∀ J, Qy J) :=
  if wfG Λ X.F X.J (X.j+1) X.Q ∧ X.y = inA G X.J (X.y X.J) then
    zip (inQ G X.J ((G _).pd (X.Q X.J))) (inA G X.J (G _).a0)
      ((Λ X.F X.J).fr X.j X.c (X.Q X.J) X.c' (X.y X.J))
      (((Λ X.F X.J).qt X.j (X.Q X.J)).map (inA G X.J) (inQ G X.J)) (R X.J X.j)
  else .rej
theorem protG_le (X) : (protG Λ X).CoinLe (2 * R X.J X.j) := by
  unfold protG; split
  · exact zip_le _ _ _ _ _ ((Λ _ _).cnt _ _ _ _ _ ‹wfG _ _ _ _ _ ∧ _›.1.1)
  · trivial
theorem protG_ok (hε : ε < 1) (X : Stm Fi Cf (∀ J, Qy J) (∀ J, A J))
    (hw' : wfG Λ X.F X.J (X.j+1) X.Q) (h1 : X.c' = (F X.F)^[L ^ (X.j+1)] X.c)
    (h2 : X.y = inA G X.J ((Λ X.F X.J).ans (X.j+1) X.c (X.Q X.J))) :
    Ok ε (fun _ => True) (fun _ => ¬ True) (protG Λ X).fr ∧
    (protG Λ X).Follows ε (wfG Λ X.F X.J (X.j+1))
      (fun Q => inA G X.J ((Λ X.F X.J).ans (X.j+1) X.c (Q X.J))) (R X.J X.j) := by
  have hw := hw'.1
  have e : X.y X.J = (Λ X.F X.J).ans (X.j+1) X.c (X.Q X.J) := by rw [h2]; simp [inA]
  have hp := (Λ X.F X.J).pd_ok _ X.c _ hw
  rw [protG, if_pos ⟨hw', by rw [e, h2]⟩]
  refine zip_ok hε (wfG_in Λ hp.1) (by simp [inQ, hp.2]) ?_ _ _
    (((Λ _ _).tight _ _ _ _ _ hw).1 ⟨h1, e⟩) ((Λ _ _).cnt _ _ _ _ _ hw)
  rw [e, h1]
  exact Fits.map _ _ (fun Q => wfG_in Λ) (fun Q => by simp [inQ]) ((Λ _ _).fits _ _ _ hw)

/-- the stacked scheme -/
noncomputable def stkG {Z D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] (hε : ε < 1) (hL : 2 ≤ L)
    (f : Fi → Z → Z) (out : Fi → Cf → Z) (ini : Fi → Z → Cf)
    (out_F : ∀ φ c, out φ (F φ c) = f φ (out φ c)) (out_ini : ∀ φ z, out φ (ini φ z) = z)
    (enc : (Σ X, (protG Λ X).fr.Node) → D) (inj : Function.Injective enc)
    (dec : ∀ X n, Ω (enc ⟨X, n⟩) → (protG Λ X).fr.Coin n)
    (unif : ∀ X n (p : (protG Λ X).fr.Coin n → Prop),
      dens (fun w => p (dec X n w)) = @dens _ ((protG Λ X).fr.coinFin n) p) :
    Stk Fi Cf Z (∀ J, Qy J) (∀ J, A J) D Ω ε where
  L := L
  hL := hL
  F := F
  f := f
  out := out
  ini := ini
  out_F := out_F
  out_ini := out_ini
  R := R
  emp J := (G J).emp
  wf := wfG Λ
  ans φ J j c Q := inA G J ((Λ φ J).ans j c (Q J))
  split J j d Q := inQ G J ((G J).split j d (Q J))
  comb J j Q ys := inA G J ((G J).comb j (Q J) (ys.map (· J)))
  wf_emp φ J := ⟨(Λ φ J).wf_emp, by simp [inQ]⟩
  wf_split φ J j d Q h hd := wfG_in Λ ((Λ φ J).wf_split j d _ h.1 hd)
  combAns φ J j c Q h := by
    rw [← (Λ φ J).combAns j c _ h.1, List.map_map]; congr 3; funext d; simp [inA, inQ]
  prot := protG Λ
  True_ X := wfG Λ X.F X.J (X.j+1) X.Q ∧ X.c' = (F X.F)^[L ^ (X.j+1)] X.c ∧
    X.y = inA G X.J ((Λ X.F X.J).ans (X.j+1) X.c (X.Q X.J))
  true_iff X h := and_iff_right h
  tight X := ⟨fun h => (protG_ok Λ hε X h.1 h.2.1 h.2.2).1, fun h => by
    unfold protG; split
    · rename_i g
      exact zip_dm _ _ _ (((Λ _ _).tight _ _ _ _ _ g.1.1).2 fun x => h ⟨g.1, x.1, by rw [g.2, x.2]⟩)
    · trivial⟩
  protFollows X _ h := (protG_ok Λ hε X h.1 h.2.1 h.2.2).2
  enc := enc
  inj := inj
  dec := dec
  unif := unif
end
#print axioms stkG
#print axioms fam_fits
end IncrementalProofs
