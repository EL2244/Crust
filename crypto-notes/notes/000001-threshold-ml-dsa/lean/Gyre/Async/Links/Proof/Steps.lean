import Gyre.Async.Links.Statement.Digests
import Gyre.Async.Links.Proof.Fit
import Gyre.Async.Proof.Keys.CoverText
/-! # The game with ideal digests is a sound arena -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Gyre.Async.Base.Cover Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {H : Bytes → Common.Out}

omit [Field L] [Algebra Fq L] in
theorem parties_set {σ : State ℕ (V L)} {pid x} (h : σ.running pid = some x) {y : Proc ℕ (V L)} (e : y.party = x.party) :
    (σ.procs.set pid y).map (·.party) = parties σ := by
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_set, List.getElem_map]
  split
  · subst_vars; rfl
  · rfl
theorem step_keeps {c : Ctx Fq (V L) ℕ} {F a} {σ σ' : State ℕ (V L)} (h : c.step F a σ = some σ') :
    σ.net <+: σ'.net ∧ parties σ' = parties σ ++ born a := by
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff, born, List.append_nil] at h ⊢
  · split at h <;> cases h; exact ⟨List.prefix_rfl, by simp [parties]⟩
  · obtain ⟨x, r, rfl⟩ := h; exact ⟨List.prefix_rfl, parties_set r rfl⟩
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact ⟨List.prefix_append .., parties_set r rfl⟩
  · obtain ⟨x, r, _, _, rfl⟩ := h; exact ⟨List.prefix_append .., parties_set r rfl⟩
  · obtain ⟨x, r, _, _, h⟩ := h; split at h <;> cases h; exact ⟨List.prefix_append .., parties_set r rfl⟩
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact ⟨List.prefix_append .., parties_set r rfl⟩
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact ⟨List.prefix_rfl, parties_set r rfl⟩
theorem born_named {xs} {a a' : Act ℕ (V L)} (h : Digests.named p xs a = some a') : born a' = born a := by
  unfold Digests.named at h
  split at h
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h <;> cases h; rfl
    · cases h
  all_goals cases h; rfl
theorem born_resolve {τ ς σ} {a a' : Act ℕ (V L)} (h : p.resolve τ ς σ a = some a') : born a' = born a := by
  unfold Game.Setup.resolve at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · unfold Base.Setup.resolve₂ at h
    split at h
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · split at h <;> cases h; rfl
      · cases h
    · cases h; rfl
    · unfold resolve at h
      split at h
      · split at h <;> cases h; rfl
      · split at h
        · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
        · cases h
      all_goals cases h
      all_goals rfl
theorem step_arrive {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} {pid i : ℕ} {y : Sent L} (hy : σ.net[i]? = some y)
    (own : (parties σ)[pid]? = some y.x.1) : (c.step .none (.arrive pid i) σ).filter p.Capped = hearing p c pid y.p y.x.2 σ := by
  refine congrArg _ ?_
  simp only [Ctx.step, hy, Option.bind_some]
  rcases r : σ.running pid with _ | x
  · rfl
  · rw [parties, List.getElem?_map, (Option.filter_eq_some_iff.1 r).1] at own
    exact if_pos (Option.some.inj own).symm
theorem step_absent {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} {i j : ℕ} (b : ¬ (i < σ.procs.length ∧ j < σ.net.length)) :
    c.step .none (.arrive i j) σ = none := by
  rcases not_and_or.1 b with b | b
  · simp [Ctx.step, State.running, List.getElem?_eq_none (not_lt.1 b)]
  · simp [Ctx.step, List.getElem?_eq_none (not_lt.1 b)]
theorem law_unif {β γ : Type} [Fintype β] [Nonempty β] (f : β → Coin.P γ) (T) :
    Coin.law (Coin.unif β >>= f) T = (unif β).bind fun b => Coin.law (f b) T := by
  let e := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := β))).symm).symm
  rw [← unif_map_equiv e, PMF.bind_map]; rfl
theorem law_draw {β γ : Type} [Fintype β] [Nonempty β] {f : β → Coin.P Bool} {g : β → PMF γ} {F : γ → ENNReal} {T}
    (h : ∀ b, Coin.law (f b) T true = mean (g b) F) : Coin.law (Coin.unif β >>= f) T true = mean (unif β >>= g) F := by
  rw [law_unif]; exact (PMF.bind_apply ..).trans ((tsum_congr fun b => congrArg _ (h b)).trans (mean_bind ..).symm)
variable [Fintype L] {Ex : Game.Rho → Arith.Mat}
theorem digests_sound : Sound (digests p H Ex) where
  act t a σ := by
    simp only [acts, reply]
    rcases e : (Digests.named p (p.hide σ).procs a).bind (p.move t.τ t.ς ((t.ctx p H).step .none) · σ) with _ | σ'
    · exact .inl rfl
    · refine .inr ⟨seen p σ', σ', rfl, ?_, ?_⟩
      · simp only [seen, cover, Game.Setup.hide, Base.Setup.blank₂, blank, List.map_map]
        rfl
      obtain ⟨a₁, h₁, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨e, -⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨a₂, h₂, e⟩ := Option.bind_eq_some_iff.1 e
      rw [id, ← born_named h₁, ← born_resolve h₂]; exact step_keeps e
  query t x σ h := by
    rcases x with ((x | _ | _ | a) | _ | _) | _
    · simp only [reply]; generalize onPlace _ x = y; cases y <;> rfl
    · rfl
    · rfl
    · cases h
    all_goals rfl
  named := by rintro (((_ | _ | _ | a) | _ | _) | _) <;> simp
  inj a b e := by simpa using e
  ends := fun ⟨a, b, c, m⟩ => by
    simp only [seen, cover, Game.Setup.hide, Base.Setup.blank₂, blank, List.map_cons, List.map_nil, List.headD_cons]
    cases m <;> simp only [] <;> (try split) <;> simp
  arrive t σ pid i y hy own := by
    simp only [← step_arrive (c := t.ctx p H) hy (Option.filter_eq_some_iff.1 own).1]; rfl
  absent t σ i j b := by
    change (((t.ctx p H).step .none (.arrive i j) σ).filter p.Capped).getD σ = σ
    rw [step_absent b]; rfl
  finite a σ := by
    let X : Place (V L) ⊕ MulCall (V L) ⊕ SaltName (V L) ⊕ PadName L → Type :=
      fun | .inl _ => V L | .inr (.inl _) => V L | .inr (.inr (.inl _)) => Fin (2 ^ 256) | .inr (.inr (.inr _)) => V L
    have : ∀ i, Finite (X i) := by rintro (_ | _ | _ | _) <;> (dsimp only [X]; infer_instance)
    let tb (u : Com × (Omega → Game.Rho)) (z : (i : _) → X i) : Tables L := ⟨(u.1, u.2, Ex), fun x => z (.inl x),
      fun x => z (.inr (.inl x)), fun x => (z (.inr (.inr (.inl x)))).val, fun x => z (.inr (.inr (.inr x)))⟩
    refine (Set.finite_iUnion fun u => finite_range (f := fun z => (acts (digests p H Ex) (tb u z) a σ).2) fun z => ?_).subset ?_
    · exact Loc.comp (fun o : Option (State ℕ (V L)) => o.getD σ) (Loc.bind (.const _) fun a' =>
        Coupling.Cover.move_loc (H := fun _ => H) p (u.1, u.2, Ex) (fun x => read_near z (.inl x)) (fun x => read_near z (.inr (.inl x)))
          (fun x => (read_near z (.inr (.inr (.inl x)))).comp Fin.val) (fun x => read_near z (.inr (.inr (.inr x)))) (fun _ => rfl) a' σ)
    · rintro _ ⟨S, t, h, rfl⟩
      have r : t.u.2.2 = Ex ∧ ∀ x, t.ς x < 2 ^ 256 := by
        iterate 6 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
        obtain rfl := (PMF.mem_support_pure_iff ..).1 h
        exact ⟨rfl, fun x => Fin.isLt _⟩
      obtain ⟨⟨c, g, _⟩, τ, υ, ς, π⟩ := t
      obtain ⟨rfl, b⟩ := r
      exact Set.mem_iUnion.2 ⟨(c, g), (fun | .inl x => τ x | .inr (.inl x) => υ x | .inr (.inr (.inl x)) => ⟨ς x, b x⟩
                                           | .inr (.inr (.inr x)) => π x), rfl⟩
omit [Field L] [Algebra Fq L] [Fintype L] in
theorem law_last {K : Coin.P Bool} {F : Prop} (h : ∃ b, K = pure b ∧ (b = true ↔ F)) (T) : Coin.law K T true = ind F := by
  obtain ⟨b, rfl, e⟩ := h
  change PMF.pure b true = _
  cases b <;> simp [ind, ← e]
theorem law_seeded (t : Tables L) (c : Coin.Prog (Call₂ (V L) ⊕ Omega) Reply Forgery) {K : Forgery × State ℕ (V L) → Coin.P Bool}
    {F : Forgery × State ℕ (V L) → Prop} (h : ∀ r, ∃ b, K r = pure b ∧ (b = true ↔ F r)) (σ T) : Coin.law (((Prod.fst <$> c.serve (fun
        | .inl x, _ => (·, ()) <$> Coin.call x
        | .inr ω, _ => pure (t.u.2.1 ω, ())) () : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery).serve
      (fun x σ => pure (reply p H t.τ t.υ t.ς ((t.ctx p H).step .none) x σ)) σ) >>= K) T true =
    mean (lawWith (host (digests p H Ex) t) (ofCoins c) σ) fun r => ind (F r) := by
  induction c generalizing σ with
  | ret a => exact (law_last (h (a, σ)) T).trans (mean_pure (a, σ) fun r => ind (F r)).symm
  | coin n f ih =>
    simp only [ofCoins, lawWith, mean_bind]
    exact (PMF.bind_apply ..).trans (tsum_congr fun i => congrArg _ (ih i _))
  | ask x f ih =>
    simp only [ofCoins, lawWith, PMF.pure_bind]
    rcases x with x | ω <;> exact ih _ _
theorem tied : Tied L := fun p H Ex S 𝒜 => by
  constructor <;>
  · rw [chance_eq]
    refine congrArg ENNReal.toReal (.symm ?_)
    iterate 6 refine law_draw fun _ => ?_
    refine .trans ?_ (mean_pure ..).symm
    refine law_seeded ⟨_, _, _, _, _⟩ _ (fun ⟨f, σ⟩ => ⟨_, rfl, decide_eq_true_iff⟩) _ _
end Gyre.Async.Links
