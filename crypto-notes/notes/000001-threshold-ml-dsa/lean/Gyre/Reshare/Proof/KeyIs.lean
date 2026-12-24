import Gyre.Reshare.Proof.Apart
import Gyre.Reshare.Proof.Luck
import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.Batch
import Gyre.Engine.Proof.GyreGood
/-! # The stored key is the drawn key, honest shares fit, and a resharing keeps the key -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
open Gyre.Engine (keyRest gyre gyreGood)
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

section
variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include G B hL
/-- The key that a fit key generation stored is the key of its material. -/
theorem Basic.born_key {j c r M V rho t v} (hd : (j, .born c r M V rho t, v) ∈ s.disk) (fit : c.Fit) :
    ∃ k : KeyDraw, materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)) = some k.material ∧
      ∀ k : KeyDraw, materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)) = some k.material →
        rho = k.2.2 ∧ t = image (E k.2.2) k.key ∧ (fun i => (keyPoly Γ H E ω (.born c r M V rho t) i).eval 0) = modq k.key.1 := by
  obtain ⟨-, x, hx, hxv, -⟩ := B.stored j _ v hd
  have hst := (B.born_spec G hL hd fit ω).2.1
  obtain ⟨⟨U, hU⟩, a₀, lk⟩ := B.born_head G hL hd fit
  have tv := B.locked G hL (sid := (⟨.keygen c, r⟩, M)) fit hx (hxv ▸ lk)
  obtain ⟨D, h, V₀, o₀, e₀, a₁, a₂, -⟩ := a₀.shape
  rw [e₀] at hU
  subst hU
  rw [hxv] at tv
  have ec := clear_eq (H := H) (E := E) G ω (⟨.keygen c, r⟩, M) D h
  have flag (W : View p) := (congrArg Prod.snd (ec W)).trans
    (congrArg Prod.snd (skeleton_bare (H := H) (E := E) G ω (⟨.keygen c, r⟩, M) (.dealt D h :: W))).symm
  have tv : (clear Γ H E ω (⟨.keygen c, r⟩, M) D h fun i =>
    ((⟨.keygen c, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω) i).eval 0).True (V₀ ++ [o₀] ++ U) := tv
  have l₁ := (flag (V₀ ++ [o₀])).trans ((congrArg Prod.snd (skeleton_dealt _ D h _)).trans a₂)
  have l₂ := (flag V₀).trans ((congrArg Prod.snd (skeleton_dealt _ D h _)).trans a₁)
  have lock : (clear Γ H E ω (⟨.keygen c, r⟩, M) D h fun i =>
      ((⟨.keygen c, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω) i).eval 0).LocksAt (V₀ ++ [o₀]) :=
    ⟨l₁, by rw [List.dropLast_concat]; exact l₂⟩
  obtain ⟨hn, after⟩ := Engine.keygen_after (p := p) (Γ := Γ) (H := H) (s1 := 0) (V₀ := V₀ ++ [o₀]) (h := lock)
  have em : materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)) =
      (walk (keyPrepare fun i => tapeClear ω (⟨.keygen c, r⟩, M) D h (2944 + i)) (V₀ ++ [o₀])).join := by
    simp only [materialOf, Reshare.used, e₀]
  have fin : ((keyRest E (materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)))).run U).1 =
      .store rho t fun i => (keyPoly Γ H E ω (.born c r M (.dealt D h :: (V₀ ++ [o₀]) ++ U) rho t) i).eval 0 := by
    rw [em]
    refine (congrArg Prod.fst (after U)).symm.trans ((congrArg Prod.fst (ec _)).trans ?_)
    exact congrArg (Plan.map (eval 0)) hst
  have tU : (keyRest E (materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)))).True U := by
    have := tv.suffix
    have e₁ := congrArg Prod.fst (after [])
    rw [List.append_nil] at e₁
    rw [em]
    exact (congrArg (fun c : Plan Fq => c.True U) e₁).mp this
  have ew : materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)) =
      (keyPrepare fun i => tapeClear ω (⟨.keygen c, r⟩, M) D h (2944 + i)).run.2 := by
    have pass : Plan.Pass _ _ := ⟨lock, tv.prefix (List.prefix_append _ _)⟩
    simp only [clear, program, if_pos hn, Engine.keygen_eq] at pass
    rw [em, Engine.walk_of_pass pass]; rfl
  have key : ∀ k : KeyDraw, materialOf ω (Reshare.used Γ H E s (⟨.keygen c, r⟩, M)) = some k.material → rho = k.2.2 ∧
      t = image (E k.2.2) k.key ∧ (fun i => (keyPoly Γ H E ω (.born c r M (.dealt D h :: (V₀ ++ [o₀]) ++ U) rho t) i).eval 0) =
        modq k.key.1 := by
    intro k this
    rw [this] at fin tU
    rcases Engine.keyRest_some E k.material U with ⟨-, c⟩ | ⟨-, c⟩ | ⟨_, -, c⟩ | ⟨o, o', rfl, c⟩ | c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c
      injection c with c₁ c₂ c₃
      have r := (Engine.keyRest_true E _ o o' tU).2.2
      have r' := Circuit.Main.generates.2 E k
      rw [r] at r'
      injection r' with r₁ r₂
      exact ⟨c₁.trans r₁, c₂.trans r₂, c₃⟩
    · rw [fin] at c; cases c
  obtain ⟨Ψ, hΨ⟩ := Circuit.Main.generates.1
  obtain ⟨⟨κ, k⟩, e⟩ := Ψ.surjective ((fun i => tapeClear ω (⟨.keygen c, r⟩, M) D h (2944 + i)), Classical.arbitrary _)
  have := congrArg Prod.snd (hΨ κ k)
  rw [e] at this
  refine ⟨k, ?_, key⟩
  rw [← ew] at this
  cases hk : (keyPrepare κ).run.2 with
  | none => rw [hk] at this; rw [this] at fin; simp only [Option.map_none, Engine.keyRest_none] at fin; cases fin
  | some _ => rw [hk] at this; exact this
/-- Along the line of a stored fit name the secret and the public key are those of its root. -/
theorem Basic.line_zero {j name v} (hd : (j, name, v) ∈ s.disk) (fit : name.Fit) (ω' : Coins p) : name.key = name.root.key ∧
    ∀ i, (keyPoly Γ H E ω' name i).eval 0 = (keyPoly Γ H E ω' name.root i).eval 0 := by
  induction name generalizing j v with
  | born => exact ⟨rfl, fun _ => rfl⟩
  | moved old c r M V ih =>
    obtain ⟨i, x, D, h, -, -, rfl, -, hi⟩ := (B.key_spec G hL hd fit).2.2.2.2 _ _ _ _ _ rfl
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨a, b⟩ := ih (stored_mem hu) fit.1
    exact ⟨a, fun k => (zero_moved ω' old c r M D h _ k).trans (b k)⟩
theorem Basic.line_key {j name v} (hd : (j, name, v) ∈ s.disk) (fit : name.Fit) :
    ∃ k : KeyDraw, materialOf ω (Reshare.used Γ H E s name.root.sid) = some k.material ∧
      ∀ k : KeyDraw, materialOf ω (Reshare.used Γ H E s name.root.sid) = some k.material →
        name.root.key = (k.2.2, image (E k.2.2) k.key) ∧ (fun i => (keyPoly Γ H E ω name.root i).eval 0) = modq k.key.1 := by
  obtain ⟨i, hi⟩ := (B.key_spec G hL hd fit).2.2.2.1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hi
  have fr := fit.root
  obtain ⟨c, r, M, V, rho, t, e⟩ := name.root_born
  rw [e] at hu fr ⊢
  obtain ⟨k, a, b⟩ := B.born_key G hL (stored_mem hu) fr
  exact ⟨k, a, fun k hk => let ⟨b₁, b₂, b₃⟩ := b k hk; ⟨Prod.ext b₁ b₂, b₃⟩⟩
end

theorem keyIs : KeyIs := by
  intro p Γ G H E g N π ω₁ ω₂ k δ s name L hh hn i hs
  obtain ⟨s₁, F⟩ := hh.final G
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  have hd := stored_mem (F.ext.stored hv)
  obtain ⟨sid, c, hg, -, -, ek, eb⟩ := F.key_sid
  rw [F.ext.born_get hn.1] at hg
  cases hg
  obtain ⟨k', a, b⟩ := F.basic.line_key G F.luck hd hn.2
  obtain ⟨z₁, z₂⟩ := F.basic.line_zero G F.luck hd hn.2 ω₁
  obtain ⟨b₁, b₂⟩ := b k (L.key _ ek (F.batch G (eb ▸ List.mem_cons_self)).2.2.2.2.1 (by rw [a]; rfl))
  exact ⟨z₁.trans b₁, (funext z₂).trans b₂⟩

theorem coeff_spec {c : Committee p} (ok : c.Ok) {y : Fq[X]} (hy : y.natDegree ≤ c.f) :
    c.cut (fun k : Fin (p.f + 1) => y.coeff k.val) = (fun k => y.coeff k.val) ∧
      ∀ j, c.at (fun k => y.coeff k.val) j = y.eval (c.point j) := by
  refine ⟨funext fun k => ?_, fun j => ?_⟩
  · unfold Committee.cut
    split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hy.trans ok.2.2.2.1)), Committee.at, Finset.sum_range]
/-- An event that needs luck is no likelier than luck. -/
theorem le_luck (𝒜 : Adversary p) {qG a : ℕ} (hb : Bounded 𝒜 qG a) (P : State p → Prop)
    (hP : ∀ ω s, Reached gyre H E ω s → P s → Lucky gyre H E ω s) : (World.plain H E).Pr (do
      let (_, s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
      pure (P s)) ≤ (qG + p.T * a) * luck p := by
  refine le_trans ?_ (luckBound p gyre H E 𝒜 qG a hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance gyre H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real gyre H E 𝒜 ω)) fun y => Common.ind (Lucky gyre H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [luck_eq, ← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Engine.closed_law_bind _ _)).trans_le ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real gyre H E 𝒜 ω)).trans_le ?_
  rw [mean_bind]
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ?_
  refine ((congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)).trans_le (ind_mono ?_)
  exact hP ω _ (real_reached 𝒜 ω y hy)

theorem Basic.shares_fit (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit) (V : View p) :
    ∃ P : List (Poly p), (∀ c ∈ P, sid.1.com.cut c = c) ∧ ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j) := by
  by_cases hk : ∃ old new, sid.1.kind = .reshare old new
  · refine ⟨[], by simp, fun j v hv => ?_⟩
    have := (B.shares G hL fit hv).1
    obtain ⟨old, new, hk⟩ := hk
    simpa only [hk, if_true, List.map_nil] using this
  by_cases hs : ∃ j v, (j, sid, Statement.shares V v) ∈ s.said
  swap
  · exact ⟨[], by simp, fun j v hv => (hs ⟨j, v, hv⟩).elim⟩
  obtain ⟨j₀, v₀, h₀⟩ := hs
  obtain ⟨x, hx, -⟩ := B.said j₀ sid _ h₀
  have ok := (B.listed hx).1.1
  have deg := (B.shares G hL fit h₀).2
  refine ⟨(sharing Γ H E ω sid V).1.front.2.1.map fun y k => y.coeff k.val, fun c hc => ?_, fun j v hv => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact (coeff_spec ok (deg y hy)).1
  · have := (B.shares G hL fit hv).1
    replace this : v = (sharing Γ H E ω sid V).1.front.2.1.map (eval (sid.1.com.point j)) := by
      split at this
      · rename_i e; exact (hk ⟨_, _, e⟩).elim
      · simpa using this
    rw [this, List.map_map]
    exact List.map_congr_left fun y hy => ((coeff_spec ok (deg y hy)).2 j).symm
theorem unfit_lucky (G : Γ.Good) (hs : Reached Γ H E ω s) (h : ∃ sid : Sid p, ∃ V, sid.1.Fit ∧ ¬ ∃ P : List (Poly p),
    (∀ c ∈ P, sid.1.com.cut c = c) ∧ ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j)) : Lucky Γ H E ω s := by
  obtain ⟨sid, V, fit, h⟩ := h
  by_contra hL
  exact h (((reaches p Γ G H E ω).2 s hs).shares_fit G hL fit V)
theorem fits : Fits := by
  intro p H E 𝒜 qG a hb
  have := le_luck (H := H) (E := E) 𝒜 hb (fun s => ∃ sid : Sid p, ∃ V, sid.1.Fit ∧ ¬ ∃ P : List (Poly p), (∀ c ∈ P, sid.1.com.cut c = c) ∧
      ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j)) fun _ _ hs h => unfit_lucky gyreGood hs h
  convert this using 3

theorem keeps : Keeps := by
  intro p H E 𝒜 qG a hb
  refine le_luck 𝒜 hb (fun s => ∃ x ∈ s.disk, x.2.1.Fit ∧ ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧
      ∀ name : Name p, name.Fit → name.root = x.2.1.root → ∃ P : Fin (5 * 256) → Poly p, ∀ k,
      name.com.cut (P k) = P k ∧ ((∃ j, (s.stored j name).isSome) → P k 0 = modq key.1 k) ∧
        ∀ j v, (j, name, v) ∈ s.disk → v k = name.com.at (P k) j) ?_
  rintro ω s hs ⟨⟨j, name, v⟩, hd, fit, h⟩
  by_contra hL
  have B := (reaches p gyre gyreGood H E ω).2 s hs
  have I := B.inv gyreGood hL
  obtain ⟨k, a, b⟩ := B.line_key gyreGood hL hd fit
  obtain ⟨b₁, b₂⟩ := b k a
  refine h ⟨k.key, size_key k, by rw [(B.line_zero gyreGood hL hd fit ω).1, b₁], fun n nf e => ?_⟩
  by_cases hn : ∃ i u, (i, n, u) ∈ s.disk
  swap
  · refine ⟨0, fun k => ⟨n.com.cut_zero, fun ⟨i, hi⟩ => ?_, fun i u hu => (hn ⟨i, u, hu⟩).elim⟩⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hi
    exact (hn ⟨i, u, stored_mem hu⟩).elim
  obtain ⟨i, u, hu⟩ := hn
  obtain ⟨ok, -, -, -, deg, -⟩ := I.stored i n u hu nf
  refine ⟨fun k e => (keyPoly gyre H E ω n k).coeff e.val, fun c => ⟨(coeff_spec ok (deg c)).1, fun _ => ?_, fun i' u' hu' => ?_⟩⟩
  · show (keyPoly gyre H E ω n c).coeff 0 = _
    rw [coeff_zero_eq_eval_zero, (B.line_zero gyreGood hL hu nf ω).2, e]
    exact congrFun b₂ c
  · rw [(coeff_spec ok (deg c)).2, (I.stored i' n u' hu' nf).2.2.2.1]
end Gyre.Reshare
