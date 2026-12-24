import Sylvanite.Proof.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Quantum.HideDefs
import Sylvanite.Proof.Math.Protocol.Omu.IdealAlg
import Sylvanite.Proof.Math.Protocol.Omu.IdealEager
/-!
The last game of one-more unforgeability as a game with hidden points. The tag and input hashes of
the key are fixed (`Base`). The hidden table holds the symbols and the output of every input.
-/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite}

variable (S) in
abbrev J := S.SymQ ⊕ S.H.Tag × S.H.Input
abbrev N : J S → Type := SumR (fun _ => S.P.Mu) fun _ => S.H.Out
instance (j : J S) : Fintype (N j) := by cases j <;> infer_instance
instance (j : J S) : Nonempty (N j) := by cases j <;> infer_instance
variable (S) in
abbrev Ω := ∀ j : J S, N j
def syms (ω : Ω S) : S.SymQ → S.P.Mu := fun q => ω (.inl q)

/-- The tag hashes and input hashes under `kid`. -/
abbrev baseQ (kid : S.H.Kid) : S.H.Tag ⊕ S.H.Tag × S.H.Input → S.Q
  | .inl t => .inl (.ht kid t)
  | .inr p => .inl (.h1 kid p.1 p.2)
abbrev Base (kid : S.H.Kid) := ∀ i, S.R (baseQ kid i)

variable {kid : S.H.Kid} (b : Base kid)
def Base.h (t : S.H.Tag) : Option (Fin S.P.e → S.P.F) := S.H.toH (b (.inl t))
def Base.x (t : S.H.Tag) (i : S.H.Input) : S.P.F := S.H.toX (b (.inr (t, i)))
/-- The point whose symbol gives the output at the tag and input `p`. -/
def Base.pt (p : S.H.Tag × S.H.Input) : S.SymQ := ((b.h p.1).getD 0, b.x p.1 p.2)
noncomputable def Base.tab : Log S.Q S.R := Finset.univ.toList.map fun i => ⟨baseQ kid i, b i⟩

/-- Final hashes are keyed by tag and input, check hashes by tag and ciphertext. -/
def key (kid : S.H.Kid) : S.Q → Option ((S.H.Tag × S.H.Input) ⊕ S.H.Tag × S.P.Ct)
  | .inl (.h2 k t i _) => if k = kid then some (.inl (t, i)) else none
  | .inl (.hc k t ct _ _) => if k = kid then some (.inr (t, ct)) else none
  | _ => none

noncomputable abbrev hide : Hide S.R (N (S := S)) where
  K := (S.H.Tag × S.H.Input) ⊕ S.H.Tag × S.P.Ct
  D := S.H.Dig
  key := key kid
  Ok ρ := ∀ p, ρ (.inl (b.pt p)) ≠ none → ρ (.inr p) ≠ none
  p := (S.P.l : ℝ≥0∞)⁻¹
  β := (Fintype.card S.H.Out : ℝ≥0∞)⁻¹

/-- The final hash at the right symbol. -/
abbrev outQ (ω : Ω S) (p : S.H.Tag × S.H.Input) : S.Q :=
  .inl (.h2 kid p.1 p.2 (syms ω (b.pt p) : S.P.Mu))

theorem valid_sym {ρ : Hidden.Part (N (S := S))} (q : S.SymQ) (hq : ρ (.inl q) = none)
    {φ : Ω S → Prop} (h : ∀ ω, Cons ρ ω → ∀ v v' : S.P.Mu, φ (Function.update ω (.inl q) v) →
      φ (Function.update ω (.inl q) v') → v = v') : Hidden.Valid ρ φ (S.P.l : ℝ≥0∞)⁻¹ := by
  have := Hidden.Valid.of_unique (.inl q : J S) hq h
  rwa [show Fintype.card (N (S := S) (.inl q)) = S.P.l from S.P.card_Mu] at this

theorem out_dich (p : S.H.Tag × S.H.Input) (ρ) (h : (hide b).Ok ρ) :
    Hide.Known ρ (fun ω => (⟨outQ b ω p, ω (.inr p)⟩ : Σ q, S.R q)) ∨
      (hide b).Spread ρ fun ω => outQ b ω p := by
  by_cases e : ρ (.inl (b.pt p)) = none
  · refine .inr fun q => valid_sym _ e fun ω _ v v' h h' => ?_
    have := h.trans h'.symm
    simp only [outQ, syms, Function.update_self, Sum.inl.injEq, HQ.h2.injEq, true_and] at this
    exact Subtype.ext this
  · refine .inl fun ω ω' => ?_
    simp only [outQ, syms]
    rw [Hidden.fill_of_ne_none e ω ω', Hidden.fill_of_ne_none (h p e) ω ω']

def outEnt (p : S.H.Tag × S.H.Input) : (hide b).Ent (.inl p) :=
  ⟨fun ω => ⟨outQ b ω p, ω (.inr p)⟩, fun _ => if_pos rfl, out_dich b p⟩

/-- At the start nothing is revealed, and every output is hidden. -/
def st₀ : (hide b).St := ⟨fun _ => none, fun | .inl p => some (outEnt b p) | .inr _ => none, []⟩

/-- The check hash of a reply. -/
abbrev chkQ (kid : S.H.Kid) (G : S.SymQ → S.P.Mu) (t : S.H.Tag) (ct : S.P.Ct)
    (h : Fin S.P.e → S.P.F) (m : S.MG) : S.Q :=
  .inl (.hc kid t ct (fun i => symG G h m (S.P.main i)) (S.P.fold fun j => symG G h m (S.P.chk j)))

variable (S) in
/-- The exponents of a fold are prime to `l`. -/
def Folds : Prop := ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l

theorem symG_fill {ρ : Hidden.Part (N (S := S))} {h m j}
    (hj : ¬ (m.1 j ≠ 0 ∧ ρ (.inl (h, m.2 j / m.1 j)) = none)) (ω ω' : Ω S) :
    symG (syms (fill ρ ω)) h m j = symG (syms (fill ρ ω')) h m j := by
  unfold symG syms
  split_ifs with h0
  · rfl
  · rw [Hidden.fill_of_ne_none (fun e => hj ⟨h0, e⟩) ω ω']

theorem symG_ne_zero {h m j} {G : S.SymQ → S.P.Mu} (hz : symG G h m j ≠ 0) (G') :
    symG G' h m j ≠ 0 := by
  unfold symG at hz ⊢
  split_ifs at hz ⊢ with h0
  · exact hz
  · exact mul_ne_zero (by simpa using h0) (mu_ne_zero _)

theorem symG_update (ω : Ω S) (h m j) (a : S.P.F) (v v' : S.P.Mu) :
    symG (syms (Function.update ω (.inl (h, a)) v)) h m j =
      symG (syms (Function.update ω (.inl (h, a)) v')) h m j
      * if decide (m.1 j ≠ 0 ∧ m.2 j / m.1 j = a) then (v : S.P.F) / v' else 1 := by
  unfold symG syms
  by_cases h0 : m.1 j = 0
  · simp [h0]
  by_cases ha : m.2 j / m.1 j = a
  · have := mu_ne_zero v'
    subst ha; simp only [h0, if_false, Function.update_self]; simp [h0]; field_simp
  · simp [ha]

theorem chk_dich (hl : Folds S) (t ct h m) (ρ : Hidden.Part N) :
    (∀ d : S.H.Dig, Hide.Known ρ fun ω => (⟨chkQ kid (syms ω) t ct h m, d⟩ : Σ q, S.R q)) ∨
      (hide b).Spread ρ fun ω => chkQ kid (syms ω) t ct h m := by
  by_cases hF : ∀ ω ω', chkQ kid (syms (fill ρ ω)) t ct h m = chkQ kid (syms (fill ρ ω')) t ct h m
  · refine .inl fun d ω ω' => ?_
    have := hF ω ω'
    simp only [chkQ, Sum.inl.injEq, HQ.hc.injEq, true_and] at this
    simp only [chkQ]
    rw [this.1, this.2]
  refine .inr fun v => ?_
  simp only [not_forall, chkQ, Sum.inl.injEq, HQ.hc.injEq, true_and] at hF
  obtain ⟨ω₀, ω₁, hne⟩ := hF
  have key : ∀ (u u' : S.P.Mu) (e : ℕ), Nat.Coprime e S.P.l → ((u : S.P.F) / u') ^ e = 1 →
      u = u' := fun u u' e he h1 => by
    have h2 : ((u : S.P.F) / u') ^ S.P.l = 1 := by rw [div_pow, u.2, u'.2, div_one]
    have := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rw [he, pow_one, div_eq_one_iff_eq (mu_ne_zero u')] at this
    exact Subtype.ext this
  by_cases h1 : (fun i => symG (syms (fill ρ ω₀)) h m (S.P.main i)) =
      fun i => symG (syms (fill ρ ω₁)) h m (S.P.main i)
  · obtain ⟨γ, hγ⟩ := Function.ne_iff.1 fun h2 => hne ⟨h1, h2⟩
    have hnz : ∀ G, S.P.fold (fun j => symG G h m (S.P.chk j)) γ ≠ 0 := fun G => by
      refine Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ fun h0 => hγ ?_
      have z : ∀ G', S.P.fold (fun j => symG G' h m (S.P.chk j)) γ = 0 := fun G' =>
        Finset.prod_eq_zero hj (by
          beta_reduce
          rw [of_not_not fun hz => symG_ne_zero (G := G') hz G h0]; exact zero_pow (by positivity))
      rw [z, z]
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin S.P.nChk, j.val / S.P.f = γ.val ∧ m.1 (S.P.chk j) ≠ 0 ∧
        ρ (.inl (h, m.2 (S.P.chk j) / m.1 (S.P.chk j))) = none := by
      by_contra hc
      refine hγ (Finset.prod_congr rfl fun j hj => ?_)
      beta_reduce; rw [symG_fill fun e => hc ⟨j, (Finset.mem_filter.1 hj).2, e⟩]
    obtain rfl : S.P.grpOf j = γ := Fin.ext hj
    refine valid_sym _ hj'.2 fun ω _ u u' e e' => ?_
    have := e.trans e'.symm
    simp only [chkQ, Sum.inl.injEq, HQ.hc.injEq, true_and] at this
    have := congrFun this.2 (S.P.grpOf j)
    rw [funext fun i => symG_update ω h m (S.P.chk i) _ u u', S.P.fold_mul, S.P.fold_bits,
      mul_eq_left₀ (hnz _)] at this
    refine key u u' _ (hl _ ?_ ?_) this
    · exact Finset.sum_pos (fun _ _ => by positivity)
        ⟨_, (S.P.mem_bitSet _ j).2 (by simpa using hj'.1)⟩
    · refine Nat.geomSum_lt le_rfl fun k hk => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact Nat.mod_lt _ S.P.hf
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    have hj : m.1 (S.P.main i) ≠ 0 ∧ ρ (.inl (h, m.2 (S.P.main i) / m.1 (S.P.main i))) = none :=
      of_not_not fun e => hi (symG_fill e _ _)
    refine valid_sym _ hj.2 fun ω _ u u' e e' => ?_
    have := e.trans e'.symm
    simp only [chkQ, Sum.inl.injEq, HQ.hc.injEq, true_and] at this
    have := congrFun this.1 i
    simp only [symG, syms, hj.1, if_false, Function.update_self] at this
    exact Subtype.ext (mul_left_cancel₀ (by simpa using hj.1) this)

def chkPt (hl : Folds S) (t ct) (h : Fin S.P.e → S.P.F) (m : S.MG) : (hide b).Pt (.inr (t, ct)) :=
  ⟨fun ω => chkQ kid (syms ω) t ct h m, fun _ => Equiv.refl _, fun _ => if_pos rfl,
    fun ρ _ => chk_dich b hl t ct h m ρ⟩

/-- The points of the main slots. -/
noncomputable def pts (m : S.MG) : Finset S.P.F :=
  Finset.univ.image fun i => m.2 (S.P.main i) / m.1 (S.P.main i)

/-- The symbols at those points, and the outputs that they give. -/
def revSet (h : Fin S.P.e → S.P.F) (A : Finset S.P.F) : Set (J S)
  | .inl q => q.1 = h ∧ q.2 ∈ A
  | .inr p => (b.pt p).1 = h ∧ (b.pt p).2 ∈ A

abbrev HM := Comp (hide b).X (hide b).XR

def reveal (h : Fin S.P.e → S.P.F) (A : Finset S.P.F) : HM b (Hidden.Part (N (S := S))) :=
  ask (Q := (hide b).X) (R := (hide b).XR) (.reveal (revSet b h A) fun ρ ω hρ p => by
    have := hρ p
    simp only [show_]
    by_cases e : (.inr p : J S) ∈ revSet b h A
    · simp [e]
    · rw [if_neg e, if_neg (show (.inl (b.pt p) : J S) ∉ revSet b h A from e)]; exact this)

/-- Bets that the output of `p` is `out`. -/
def bet (p : S.H.Tag × S.H.Input) (out : S.H.Out) : HM b Unit :=
  ask (Q := (hide b).X) (R := (hide b).XR) (.bet fun ω => ω (.inr p) = out)

variable {b} in
/-- The server's state, and its own check hashes. -/
abbrev HState (S : Suite) := S.WState × (S.H.Tag → S.P.Ct → Option S.H.Dig)

def next (s : S.WState) (tag : S.H.Tag) (ct : S.P.Ct) (m : S.MG) : S.WState :=
  ⟨Function.update s.cnt tag (s.cnt tag + 1),
    fun t c => if t = tag ∧ c = ct then some m else s.seen t c⟩

open Classical in
/-- The server that learns the hidden table only by revealing it. -/
noncomputable def srvH (hl : Folds S) (k : S.Pub) (b : Base k.kid) :
    ∀ q : S.Q ⊕ S.WitQ, HState S → HM b (SumR S.R S.WitR q × HState S)
  | .inl q, s => (·, s) <$> Hide.ask q
  | .inr (.eval tag ct w), s =>
    match b.h tag with
    | none => pure (none, s)
    | some h => if ¬ w.Short k.full h ct then pure (none, s) else
      let m := (s.1.seen tag ct).getD (w.mu, w.gamma k.full ct)
      reveal b h (pts m) >>= fun ρ =>
      let y := fun i => symG (syms (fill ρ (Classical.arbitrary _))) h m (S.P.main i)
      if S.P.nChk = 0 then pure (some ⟨y, none⟩, next s.1 tag ct m, s.2) else
      (fun d => (some ⟨y, some d⟩, next s.1 tag ct m,
          fun t c => if t = tag ∧ c = ct then some d else s.2 t c)) <$>
        (s.2 tag ct).elim (ask (Q := (hide b).X) (R := (hide b).XR)
          (.hide (.inr (tag, ct)) (chkPt b hl tag ct h m))) pure
  | .inr (.check tag input out), s =>
    if b.h tag = none ∨ b.x tag input = 0 then pure (false, s) else
    reveal b 0 ∅ >>= fun ρ =>
    match ρ (.inr (tag, input)) with
    | some o => pure (decide (o = out), s)
    | none => (fun _ => (false, s)) <$> bet b (tag, input) out

open Classical in
/-- One bet on a claimed output that is not revealed. -/
noncomputable def lastBet (fg : Option S.Forgery) : HM b Unit :=
  reveal b 0 ∅ >>= fun ρ =>
  if h : ∃ f ∈ fg, ∃ io ∈ f.2, ρ (.inr (f.1, io.1)) = none then
    bet b (h.choose.1, h.choose_spec.2.choose.1) h.choose_spec.2.choose.2
  else pure ()

variable {M : Reg S.Q}

noncomputable def playH (hl : Folds S) (A : S.WAdv M) (k : S.Pub) (b : Base k.kid) :
    Prog S.R M (hide b).X (hide b).XR Unit :=
  (A k).sim (under (srvH hl k b)) (⟨fun _ => 0, fun _ _ => none⟩, fun _ _ => none) >>= fun o =>
    inProg (lastBet b o.1)

/-! ### The game with given symbols -/

def fixG (G : S.SymQ → S.P.Mu) : ∀ q : S.HS, S.M (S.HSR q)
  | .inl q => ask q
  | .inr q => pure (G q : S.P.F)

noncomputable def runG (G : S.SymQ → S.P.Mu) (A : S.WAdv M) (k : S.Pub) :
    Prog S.R M S.Q S.R (Option S.Forgery × S.WState) :=
  (A k).sim (under fun q s => (witServer k q s).subst (fixG G)) ⟨fun _ => 0, fun _ _ => none⟩

open Classical in
noncomputable def final (G : S.SymQ → S.P.Mu) (kid : S.H.Kid) (o : Option S.Forgery × S.WState) :
    S.M Bool :=
  match o.1 with
  | none => pure false
  | some fg => if S.OneMore o.2.cnt fg then
      (allC (fg.2.map fun io => checkMS kid fg.1 io.1 io.2)).subst (fixG G) else pure false

open Classical in
/-- The hashes that must not collide. -/
noncomputable def watch (kid : S.H.Kid) (o : Option S.Forgery × S.WState) : List S.Q :=
  match o.1 with
  | none => []
  | some fg => if S.OneMore o.2.cnt fg then
      ((insert fg.1 (Finset.univ.filter fun t => o.2.cnt t ≠ 0)).toList.map fun t =>
        baseQ kid (.inl t)) ++ fg.2.map fun io => baseQ kid (.inr (fg.1, io.1)) else []

/-- What is compared. -/
def val : ∀ q : S.Q, S.R q → Option ((Fin S.P.e → S.P.F) ⊕ S.H.Tag × S.P.F)
  | .inl (.ht ..), r => if S.P.e = 0 then none else (S.H.toH r).map .inl
  | .inl (.h1 _ t _), r => some (.inr (t, S.H.toX r))
  | _, _ => none

def Collide (l : List S.Q) (H : ∀ q, S.R q) : Prop :=
  ∃ q ∈ l, ∃ q' ∈ l, q ≠ q' ∧ val q (H q) ≠ none ∧ val q (H q) = val q' (H q')

/-- The run, then the hashes at the first `n` watched points. -/
noncomputable def collG (G : S.SymQ → S.P.Mu) (A : S.WAdv M) (k : S.Pub) (n : ℕ) :
    Prog S.R M S.Q S.R (List S.Q × ∀ q, S.R q) :=
  (watch k.kid <$> runG G A k) >>= fun l => inProg ((l.take n, ·) <$> readAll ask (l.take n))

end Sylvanite.Suite.G9
