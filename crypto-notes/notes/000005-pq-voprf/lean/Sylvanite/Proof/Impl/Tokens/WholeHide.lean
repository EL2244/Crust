import Sylvanite.Proof.Impl.Tokens.ClosedWhole
/-! Issuance hides the challenge in the ungated game. The keeper and the MAC layer commute with `side`. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Gate Sylvanite.Tok.Whole Final Final.Model Final.Scheme machine
variable {Q : Type} {R : Q → Type} {Leak α ι σ : Type} {M : Model Q R}

/-- The adversary against `hideAdv` on side `b`. -/
noncomputable abbrev onSide (b : Bool) (A : M.Adv HQ (HQ.Ans Leak) α) : M.Adv UQ (UQ.Ans Leak) α :=
  Prod.fst <$> wrap (side b) A []

theorem side_comm {b} {W : ∀ q : UQ, σ → M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × σ)}
    {V : ∀ q : HQ, σ → M.Adv HQ (HQ.Ans Leak) (q.Ans Leak × σ)}
    (h : ∀ q s c, Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ o.2 = o'.1.2) (wrap W (side b q c) s)
      (wrap (side b) (V q s) c)) (A : M.Adv HQ (HQ.Ans Leak) α) (s) :
    Prod.fst <$> wrap W (onSide b A) s = onSide b (Prod.fst <$> wrap V A s) := by
  have := Bis.wrap_fst
    (k := fun q (s : _ × σ) => (fun o => (o.1.1, o.1.2, o.2)) <$> wrap W (side b q s.1) s.2)
    (k' := fun q (s : σ × _) => (fun o => (o.1.1, o.1.2, o.2)) <$> wrap (side b) (V q s.1) s.2)
    (fun x y => x.1 = y.2 ∧ x.2 = y.1) (by
      rintro q ⟨c, s⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      exact (h q s c).map fun _ _ e => e) A (s := ([], s)) (t := (s, [])) ⟨rfl, rfl⟩
  simp only [onSide, wrap_map, wrap_wrap, Functor.map_map]
  exact this

noncomputable def keeperH (l : Limits) : ∀ q : HQ, Keeper → M.Adv HQ (HQ.Ans Leak) (q.Ans Leak × Keeper)
  | .new cfg c₁ j, s => if j / 3 < l.stores ∧ cfg.failures.val ≤ l.failures then
      (fun b => (b, if b then { s with objs := s.objs ++ [⟨j / 3, 0, none, false⟩] } else s)) <$>
        call (RG := HQ.Ans Leak) (.new cfg c₁ j)
    else pure (false, s)
  | .start n op x₀ x₁ now, s =>
    if l.start ≤ now.val ∧ now.val < l.start + l.windows * (86400 - l.skew) then
      (fun a => (a, if a.isSome then { s with objs := s.objs.modify n fun o => ⟨o.user, now.val, a, false⟩ } else s)) <$>
        call (RG := HQ.Ans Leak) (.start n op x₀ x₁ now)
    else pure (none, s)
  | .step n ev fault, s =>
    match s.objs[n]? with
    | some ⟨j, t, some a, d⟩ =>
      match answer l false s ⟨j, t, some a, d⟩ ev fault a with
      | some (ev, s') => (fun r => (r, if r.2.isSome then
          { s' with objs := s'.objs.set n ⟨j, t, r.2, d || match a with | .Random _ => true | _ => false⟩ } else s)) <$>
          call (RG := HQ.Ans Leak) (.step n ev fault)
      | none => pure (([], none), s)
    | _ => pure (([], none), s)

theorem keeper_side (l b) (q : HQ) (s c) : Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ o.2 = o'.1.2)
    (wrap (keeper (M := M) (Leak := Leak) l false) (side b q c) s) (wrap (side b) (keeperH l q s) c) := by
  cases q with
  | new c₀ c₁ j =>
    simp only [side, keeperH]
    by_cases p : Admitted c c₀ c₁
    · have e : (if b then c₁ else c₀).failures = c₀.failures := by cases b; rfl; exact congrArg (·.failures) p.2.2.1
      by_cases p' : j / 3 < l.stores ∧ c₀.failures.val ≤ l.failures <;>
        simp only [if_pos, if_neg, p, p', e, not_false_eq_true, and_self, wrap_map, wrap_call, keeper, side, Functor.map_map]
      exacts [.query _ fun _ => .pure ⟨rfl, rfl, rfl⟩, .pure ⟨rfl, rfl, rfl⟩]
    · by_cases p' : j / 3 < l.stores ∧ c₀.failures.val ≤ l.failures <;>
        simp only [if_pos, if_neg, p, p', not_false_eq_true, and_self, wrap_map, wrap_call, side] <;>
        exact .pure ⟨rfl, rfl, rfl⟩
  | start n op x y now =>
    simp only [side, keeperH]
    by_cases p : ¬ op = 0#u8 <;>
      by_cases p' : l.start ≤ now.val ∧ now.val < l.start + l.windows * (86400 - l.skew) <;>
      simp only [if_pos, if_neg, ne_eq, p, p', not_false_eq_true, and_self, wrap_map, wrap_call, keeper, side,
        Functor.map_map]
    all_goals first | exact .query _ fun _ => .pure ⟨rfl, rfl, rfl⟩ | exact .pure ⟨rfl, rfl, rfl⟩
  | step n ev f =>
    simp only [side, keeperH, wrap_map, wrap_call, keeper]
    rcases s.objs[n]? with _ | ⟨j, t, _ | a, d⟩
    iterate 2 exact .pure ⟨rfl, rfl, rfl⟩
    dsimp only
    rcases answer l false s _ ev f a with _ | ⟨e, s'⟩
    · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [wrap_map, wrap_call, side, Functor.map_map]
      exact .query _ fun _ => .pure ⟨rfl, rfl, rfl⟩

variable (mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes) (own : ℕ → ι)

def sealingsH (keys : Keys ι) : ∀ q : HQ, View ι → M.Adv HQ (HQ.Ans Leak) (q.Ans Leak × View ι)
  | .new cfg c₁ j, v => (fun a => (a, v.note (Leak := Leak) own (.new cfg j) a)) <$> call (RG := HQ.Ans Leak) (.new cfg c₁ j)
  | .start n op x y now, v => (fun a => (a, v.note (Leak := Leak) own (.start n op x y now) a)) <$>
      call (RG := HQ.Ans Leak) (.start n op x y now)
  | .step n ev f, v => do
    let e ← v.1.fill (keyed mac (List.ofFn (keys (v.name own (.step n ev f))))) (.step n ev f)
    (fun a => (a, v.note (Leak := Leak) own (.step n e f) a)) <$> call (RG := HQ.Ans Leak) (.step n e f)

/-- The event of a step comes from the hash oracle alone. -/
theorem fill_alone (v : Shown) (key n ev f) : ∃ c : M.Prog Event, ∀ G RG,
    v.fill (keyed (M := M) (G := G) (RG := RG) mac key) (.step n ev f) = alone c := by
  simp only [Shown.fill]
  split
  · exact ⟨(ofBytes <| some ·) <$> hon (mac key _), fun _ _ => by simp only [keyed, alone_map]; rfl⟩
  · rename_i t u _
    exact ⟨(fun x => .Flag (decide (x = bytesV u.val))) <$> hon (mac key (bytesV t.val)), fun _ _ => by
      simp only [keyed, alone_map, Functor.map_map]⟩
  · exact ⟨pure ev, fun _ _ => rfl⟩

theorem sealings_side (keys b) (q : HQ) (v c) : Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ o.2 = o'.1.2)
    (wrap (sealings (M := M) (Leak := Leak) mac own keys) (side b q c) v)
    (wrap (side b) (sealingsH mac own keys q v) c) := by
  cases q with
  | new c₀ c₁ j =>
    simp only [side, sealingsH, wrap_map, wrap_call]
    split
    · rename_i p
      have e : (if b then c₁ else c₀).sealed = c₀.sealed := by cases b; rfl; exact congrArg (·.sealed) p.2.2.1
      refine .query _ fun ok => .pure ⟨rfl, rfl, ?_⟩
      show View.note (Leak := Leak) own v (.new _ j) ok = View.note (Leak := Leak) own v (.new c₀ j) ok
      cases ok <;> simp only [View.note, Shown.note, e]
    · exact .pure ⟨rfl, rfl, rfl⟩
  | start n op x y now =>
    simp only [side, sealingsH, wrap_map, wrap_call]
    split
    · exact .query _ fun _ => .pure ⟨rfl, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl⟩
  | step n ev f =>
    obtain ⟨p, e⟩ := fill_alone (M := M) mac v.1 (List.ofFn (keys (v.name own (.step n ev f)))) n ev f
    simp only [side, sealingsH, sealings, wrap_map, wrap_call, wrap_bind, e, wrap_alone, bind_map_left, map_bind]
    exact .same _ fun _ => .query _ fun _ => .pure ⟨rfl, rfl, rfl⟩

theorem cost_keeperH {w : (M.E ⊕ Q) ⊕ HQ → ℕ} {a} (h : ∀ q, w (.inr q) ≤ a * q.steps) (l q s) :
    (keeperH (M := M) (Leak := Leak) l q s).Cost w (a * q.steps) := by
  cases q <;> simp only [keeperH]
  case step =>
    split
    · split
      exacts [((Comp.Cost.ask ..).mono (h _)).map _, .pure ..]
    · exact .pure ..
  all_goals split; exacts [((Comp.Cost.ask ..).mono (h _)).map _, .pure ..]

theorem cost_side {w : (M.E ⊕ Q) ⊕ UQ → ℕ} {a} (h : ∀ q, w (.inr q) ≤ a * q.steps) (b) (q : HQ) (s) :
    (side (M := M) (Leak := Leak) b q s).Cost w (a * q.steps) := by
  cases q <;> simp only [side]
  case start | new => split; exacts [((Comp.Cost.ask ..).mono (h _)).map _, .pure ..]
  all_goals exact ((Comp.Cost.ask ..).mono (h _)).map _

variable {A : M.Adv HQ (HQ.Ans Leak) α} {h m : ℕ}

theorem onSide_hashes (b) (h₁ : Model.Hashes A h) : Model.Hashes (onSide b A) h :=
  (Hashes.wrap (w := fun _ => 0) (fun q s => by simpa [Model.Hashes] using cost_side (a := 0) (by simp) b q s) h₁
    (Calls.zero A) _).map _

theorem onSide_steps (b) (h₂ : Calls A HQ.steps m) : Calls (onSide b A) UQ.steps m :=
  (Calls.wrap (fun q s => by simpa [Calls] using cost_side (a := 1) (by simp) b q s) h₂ _).map _

variable [Fintype ι] [DecidableEq ι]

noncomputable def armedH (l : Limits) (A : M.Adv HQ (HQ.Ans Leak) α) : M.Adv HQ (HQ.Ans Leak) α :=
  Prod.fst <$> wrap (keeperH l) (Comp.coin (PMF.uniformOfFintype (Keys ι)) >>= fun keys =>
    Prod.fst <$> wrap (sealingsH mac own keys) A ([], [])) {}

theorem armed_side (l b) : armed mac own l (onSide b A) = onSide b (armedH mac own l A) := by
  rw [armedH, ← side_comm (keeper_side l b), armed, kept]
  congr 2
  simp only [side_comm (sealings_side mac own _ b), onSide, wrap_bind, wrap_coin, bind_map_left, map_bind]

theorem armedH_bound (hm : ∀ key x, (mac key x).QBound 1) (l) (h₁ : Model.Hashes A h) (h₂ : Calls A HQ.steps m) :
    Model.Hashes (armedH mac own l A) (h + m) ∧ Calls (armedH mac own l A) HQ.steps m := by
  refine ⟨(Hashes.wrap (w := fun _ => 0) (m := 0)
      (fun q s => by simpa [Model.Hashes] using cost_keeperH (a := 0) (by simp) l q s)
      (((Hashes.coin _ 0).bind fun _ => (Hashes.wrap (fun q v => ?_) h₁ h₂ _).map _).mono (by simp))
      (Calls.zero _) _).map _,
    (Calls.wrap (fun q s => by simpa [Calls] using cost_keeperH (a := 1) (by simp) l q s)
      (((Calls.coin _ _ 0).bind fun _ => (Calls.wrap (fun q v => ?_) h₂ _).map _).mono (by simp)) _).map _⟩ <;>
    cases q <;> simp only [sealingsH]
  exacts [(Hashes.call _).map _, (Hashes.call _).map _,
    Comp.Cost.bind (m := 0) (Wh.cost_fill _ (Wh.keyed_hashes hm _) _) fun _ => (Hashes.call _).map _,
    (Calls.call ..).map _, (Calls.call ..).map _,
    Comp.Cost.bind' (n := 0 * _) (m := 1) (Wh.cost_fill _ (Wh.keyed_calls _ _) _) (fun _ => (Calls.call ..).map _)
      (by simp [HQ.steps])]

variable {S : Scheme Q R Leak} {k : Kind} {c : ℕ}

/-- **Issuance hides the challenge, with nothing refused on the code's behalf.** -/
theorem ungated_hide (hM : M.Pointwise fun _ => True) (hL : Laws S c) {good w ε δ}
    (u : Unlinkable (S.play good M) S k w ε δ) (hm : ∀ key x, (mac key x).QBound 1) (l : Limits)
    {A : M.Adv HQ (HQ.Ans Leak) Bool} {T} (h₁ : Model.Hashes A h) (h₂ : Calls A HQ.steps m)
    (hT : (stepCount (h + m) m 0).work + w * m ≤ T) :
    gap (freePlay S M (realTokens k ⊤ false (armed mac own l (Prod.fst <$> wrap (side false) A []))))
        (freePlay S M (realTokens k ⊤ false (armed mac own l (Prod.fst <$> wrap (side true) A [])))) ≤
      2 * ε (stepCount (h + m) m 0) T +
        ∑ b, ∑ j, macAdv mac (forger S mac own l k false j (Prod.fst <$> wrap (side b) A [])) := by
  have g b : adv (Whole.game S mac own l k false (onSide b A)) (S.withClients ⊤ (veiled k b (armedH mac own l A))) ≤
      ∑ j, macAdv mac (forger S mac own l k false j (onSide b A)) := by
    rw [veiled, ← onSide, ← armed_side]
    exact (adv_le_of_close (free_close hM hL false _)).trans (Wh.gated_le S mac own k false l _)
  obtain ⟨a₁, a₂⟩ := armedH_bound mac own hm l h₁ h₂
  rw [Fintype.sum_bool]
  refine (Vault.adv_trans (Whole.game S mac own l k false (onSide false A)) _
    (Whole.game S mac own l k false (onSide true A))).trans ((add_le_add (g false) ((Vault.adv_trans _ _ _).trans
      (add_le_add (u.hide _ _ m T a₁ a₂ hT) ((adv_comm ..).trans_le (g true))))).trans_eq ?_)
  ring

end Sylvanite.Impl.Tok
