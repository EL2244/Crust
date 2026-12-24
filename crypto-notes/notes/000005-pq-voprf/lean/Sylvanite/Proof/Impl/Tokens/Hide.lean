import Sylvanite.Proof.Impl.Tokens.UnlinkTie
import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Spec.Tokens.Hide
import Sylvanite.Proof.Math.Tokens.HideHop
import Sylvanite.Proof.Math.Final.ClientLim
/-! Issuance hides the challenge: `hideAdv` is request privacy. -/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok.Hd
open Sylvanite.Tok Sylvanite.Tok.Client Sylvanite.Tok.Hide Cl Un Final Final.Model Final.Scheme Final.Cl

abbrev pairV (x : Slice U8 × Slice U8) : Sylvanite.Tok.Bytes × Sylvanite.Tok.Bytes := (bytesV x.1.val, bytesV x.2.val)

theorem adm_of (h : Refined) {s c₀ c₁} (ha : Admitted s c₀ c₁) : Adm (cfgV c₀) (cfgV c₁) := by
  have ok : ∀ c, val (accept.config_ok c) = some true → ConfigOk (cfgV c) := fun c e => by
    obtain ⟨r, e', hr⟩ := val_of_spec (h.config c)
    exact hr (Option.some.inj (e'.symm.trans e))
  obtain ⟨a₀, a₁, e, x, -⟩ := ha
  refine ⟨ok _ a₀, ok _ a₁, by rw [e]; rfl, ?_, nofun⟩
  exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (x.imp fun _ _ y => congrArg vV y.1))

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

abbrev HAns (Leak : Type) := MHQ.Ans (pd := pd) Leak

open Classical in
noncomputable def transH : ∀ q : HQ, List (Sylvanite.Tok.Bytes × Sylvanite.Tok.Bytes) →
    MHAdv M Leak pd (q.Ans Leak × List (Sylvanite.Tok.Bytes × Sylvanite.Tok.Bytes))
  | .new c₀ c₁ i, s => if Admitted s c₀ c₁ then (fun ok => (ok, if ok then (digests c₀).zip (digests c₁) ++ s else s)) <$>
      call (RG := HAns Leak) (.new (cfgV c₀) (cfgV c₁) i) else pure (false, s)
  | .start n op f o now, s => if op ≠ 0#u8 then (fun r => (r.map back, s)) <$>
      call (RG := HAns Leak) (.start n op.val (pairV (f, o)) now.val) else pure (none, s)
  | .step n ev fault, s => (fun r => ((r.1, r.2.map back), s)) <$> call (RG := HAns Leak) (.step n (eventV ev) fault)

noncomputable def toModelH (A : M.Adv HQ (HQ.Ans Leak) Bool) : MHAdv M Leak pd Bool := Prod.fst <$> wrap transH A []

/-- The adversary against request privacy. -/
noncomputable def hideRed (k : Kind) (A : M.Adv HQ (HQ.Ans Leak) Bool) : M.Adv (Cli Sides) (Cli.Ans Leak) Bool :=
  toPriv Usize.max k (toModelH A)

theorem side_rel (h : Refined) (k b) (q : HQ) (s : List _ × World) (t : List _ × Pub.BWorld pd)
    (hw : s.1 = t.1 ∧ WRel s.2 t.2) :
    Bis (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ WRel o.2.2 o'.2.2)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (tokenClients (M := M) (Leak := Leak) k ⊤ false) (side b q s.1) s.2)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (hplain Usize.max k b) (transH q t.1) t.2) := by
  obtain ⟨s, w⟩ := s
  obtain ⟨_, w'⟩ := t
  obtain ⟨rfl, hw⟩ := hw
  dsimp only at hw ⊢
  cases q with
  | new c₀ c₁ i =>
    simp only [side, transH]
    split
    · rename_i ha
      have := (call_rel (M := M) (Leak := Leak) h k ⊤ false (.new (if b then c₁ else c₀) i) w ((), w') hw).map
        (Ψ := fun o o' : Bool × List _ × _ => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ WRel o.2.2 o'.2.2)
        (f := fun o => (o.1, if o.1 then (digests c₀).zip (digests c₁) ++ s else s, o.2))
        (g := fun o => (o.1, if o.1 then (digests c₀).zip (digests c₁) ++ s else s, o.2.2))
        fun a b x => ⟨x.1, by rw [x.1], x.2⟩
      have e : val (accept.config_ok (if b then c₁ else c₀)) = some true := by cases b; exacts [ha.1, ha.2.1]
      simp only [Un.trans, if_pos e, wrap_map, wrap_call, Functor.map_map, hplain, if_pos (adm_of h ha)] at this ⊢
      cases b <;> exact this
    · exact .pure ⟨rfl, rfl, hw⟩
  | start n op f o now =>
    simp only [side, transH]
    split
    · rename_i ha
      have := (call_rel (M := M) (Leak := Leak) h k ⊤ false (.start n op f o now) w ((), w') hw).map
        (Ψ := fun o o' : _ × List _ × _ => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ WRel o.2.2 o'.2.2)
        (f := fun o => (o.1, s, o.2)) (g := fun o => (o.1, s, o.2.2)) fun a b x => ⟨x.1, rfl, x.2⟩
      have hg : op.val ≠ 0 := fun e => ha (UScalar.eq_of_val_eq e)
      simpa only [Un.trans, wrap_map, wrap_call, Functor.map_map, hplain, if_pos hg] using this
    · exact .pure ⟨rfl, rfl, hw⟩
  | step n ev f =>
    have := (call_rel (M := M) (Leak := Leak) h k ⊤ false (.step n ev f) w ((), w') hw).map
      (Ψ := fun o o' : _ × List _ × _ => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ WRel o.2.2 o'.2.2)
      (f := fun o => (o.1, s, o.2)) (g := fun o => (o.1, s, o.2.2)) fun a b x => ⟨x.1, rfl, x.2⟩
    simpa only [side, transH, Un.trans, wrap_map, wrap_call, Functor.map_map, hplain] using this

theorem rust_eq_hplain (h : Refined) (k b) (A : M.Adv HQ (HQ.Ans Leak) Bool) :
    Prod.fst <$> wrap (tokenClients k ⊤ false) (Prod.fst <$> wrap (side b) A []) {} =
      Prod.fst <$> wrap (hplain Usize.max k b) (toModelH A) blank := by
  have := Bis.wrap_fst _ (side_rel (M := M) (Leak := Leak) h k b) A (s := ([], {})) (t := ([], blank))
    ⟨rfl, .nil, rfl, rfl, rfl, rfl, rfl⟩
  rw [toModelH, wrap_map, wrap_map, wrap_wrap, wrap_wrap]
  simpa [Functor.map_map] using this

theorem hide_eq' (h : Refined) {ok} (hM : M.Pointwise ok) {k : Kind}
    (hH : ∀ H, ok H → Counted S k.outputs H) (A : M.Adv HQ (HQ.Ans Leak) Bool) :
    hideAdv S k A = S.privAdv (hideRed k A) := by
  have hU : 2 ^ 19 ≤ Usize.max := by scalar_tac
  simp only [hideAdv, hideGame, rust_eq_hplain h, hplain_eq S hM hH hU]
  rfl

/-- **Issuance hides the challenge.** -/
theorem hide_eq {ok} (hM : M.Pointwise ok) {k : Kind} (hH : ∀ H, ok H → Counted S k.outputs H)
    (A : M.Adv HQ (HQ.Ans Leak) Bool) : hideAdv S k A = S.privAdv (hideRed k A) :=
  hide_eq' S ⟨config_ok_spec, fun c m op f o now h => start_spec c h m op f o now,
    fun c m a ev h h' => step_spec c h m a ev h'⟩ hM hH A

def wStep : HQ → ℕ | .step .. => 1 | _ => 0

theorem cost_transH {v : (M.E ⊕ Q) ⊕ MHQ pd → ℕ} {a} (hv : ∀ q, v (.inr q) ≤ a * q.wStep) (q : HQ) (s) :
    (transH (M := M) (Leak := Leak) q s).Cost v (a * wStep q) := by
  cases q <;> simp only [transH]
  · split
    · exact ((Comp.Cost.ask _).mono (hv _)).map _
    · exact .pure ..
  · split
    · exact ((Comp.Cost.ask _).mono (hv _)).map _
    · exact .pure ..
  · exact ((Comp.Cost.ask _).mono (hv _)).map _

theorem toModelH_steps {m} {A : M.Adv HQ (HQ.Ans Leak) Bool} (h : Calls A wStep m) : Calls (toModelH A) MHQ.wStep m :=
  (Calls.wrap (fun q s => by
    simpa [Calls] using cost_transH (a := 1) (v := wCall M MHQ.wStep) (fun q => by simp) q s) h _).map _

/-- The reduction makes the adversary's hash queries and no others. -/
theorem hideRed_hashes {n k} {A : M.Adv HQ (HQ.Ans Leak) Bool}
    (h : Hashes A n) : Hashes (hideRed k A) n :=
  toPriv_hashes ((Hashes.wrap (w := fun _ => 0) (fun q s => by
    simpa [Hashes] using cost_transH (a := 0) (v := wHash M _) (fun q => by simp) q s) h (Calls.zero A) _).map _)

/-- It loads, starts or finishes at most once for each step. -/
theorem hideRed_calls {m k} {v : Cli Sides → ℕ} (hv : ∀ q, v q ≤ 1) {A : M.Adv HQ (HQ.Ans Leak) Bool}
    (h' : Calls A wStep m) : Calls (hideRed k A) v m := toPriv_calls hv (toModelH_steps h')

end Sylvanite.Impl.Tok.Hd
