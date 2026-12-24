import Sylvanite.Proof.Math.Quantum.PrfMake
import Sylvanite.Proof.Math.Quantum.PrfPatch
import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
/-! What the keys phase leaves: keys that decrypt, and a table without evaluation hashes. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

def wUse {S : Suite} : S.HQ → ℕ
  | .expA _ | .kid .. => 0
  | _ => 1

noncomputable def wUse₂ : Q₂ C N → ℕ := Sum.elim wUse fun _ => 0

/-- The table holds no call of H1, H2, the tag hash or the check hash. -/
def Bare (L : Log (Q₂ C N) (R₂ C N)) : Prop := (L.map fun e => wUse₂ e.1).sum = 0

theorem Bare.clear {L} (h : Bare (C := C) (N := N) L) {u} (K : Keys (C.suite N) u) : Clear K L := by
  rintro ⟨q, r⟩ he i
  have := List.sum_eq_zero_iff.1 h _ (List.mem_map_of_mem he)
  rcases q with (_ | _ | _ | _ | _ | _) | _ <;> trivial

theorem Bare.run {α} {c : Comp (Q₂ C N) (R₂ C N) α} (hc : c.Cost wUse₂ 0) {L} (h : Bare L) :
    ∀ o ∈ (c.run (ro (unif (R₂ C N))) L).support, Bare o.2 := fun o ho =>
  Nat.le_zero.1 ((run_ro_weight _ hc L o ho).trans (by rw [h]))

noncomputable def wUseZ : (C.seeding N).Q → ℕ
  | .inl (.inl q) => wUse q
  | _ => 0

theorem keyGen_bare (s) : ((C.seeding N).keyGen s).Cost wUseZ 0 := by
  have one : ∀ t, ((C.seeding N).keyAttempt t).Cost (fun q => wUseZ (.inl q)) 0 := fun t => by
    refine .bind (m := 0) (Cost.ask _) fun r => ?_
    dsimp only
    split
    · split_ifs
      · split
        · refine .bind (m := 0) (Cost.subst (w := fun _ => 0) (fun q => Cost.ask
            (w := fun q => wUseZ (.inl q)) (.inr (.inr q))) (Cost.zero _)) fun π => ?_
          split
          exacts [.bind (m := 0) (Cost.ask _) fun _ => .pure _ _, .pure _ _]
        · exact .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  refine .bind (m := 0) (.bind (m := 0) (cost_forFin (m := 0) fun _ => Cost.ask _) fun _ =>
    cost_forFin (m := 0) fun _ => Cost.ask _) fun ts =>
    Cost.subst (w := fun q => wUseZ (.inl q)) (fun q => ?_) ?_
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · generalize List.finRange _ = l
    induction l with
    | nil => exact .pure _ _
    | cons a l ih =>
      refine .bind (m := 0) ((one _).map _) fun o => ?_
      cases o
      exacts [ih, .pure _ _]

theorem keyGen_decrypts (hN : P.NoWrap) (s) :
    ((C.seeding N).keyGen s).Ends fun o => ∀ k, o = some k → Decrypts k.2 := by
  have sub : ∀ {Q Q' α} {R : Q → Type} {R' : Q' → Type} {c : Comp Q R α} {p} (h : ∀ q, Comp Q' R' (R q)),
      c.Ends p → (c.subst h).Ends p := fun h e => by
    induction e with
    | pure a ha => exact .pure _ ha
    | query q _ _ ih => exact Ends.bind' _ ih
    | sample p _ _ ih => exact .sample _ _ ih
  have one : ∀ t, ((C.seeding N).keyAttempt t).Ends fun o => ∀ k, o = some k → Decrypts k := fun t => by
    refine Ends.bind' _ fun r => ?_
    dsimp only
    split
    · split_ifs with h
      · split
        · refine Ends.bind' _ fun π => ?_
          split
          · refine Ends.bind' _ fun _ => .pure _ ?_
            rintro _ ⟨⟩
            exact keysDecrypt (S := C.suite N) hN _ rfl h.2
          · exact .pure _ (by simp)
        · exact .pure _ (by simp)
      · exact .pure _ (by simp)
    · exact .pure _ (by simp)
  refine Ends.bind' _ fun ts => sub _ ?_
  generalize List.finRange _ = l
  induction l with
  | nil => exact .pure _ (by simp)
  | cons a l ih =>
    refine Ends.bind (P := fun o => ∀ k, o = some k → Decrypts k.2)
      ((one _).bind fun o h => .pure _ ?_) fun o h => ?_
    · cases o with
      | none => simp
      | some k => rintro _ ⟨⟩; exact h _ rfl
    · cases o
      exacts [ih, .pure _ h]

variable (T : Setting C N)

theorem mk₂_bare : (mk₂ T).Cost wUse₂ 0 := by
  refine Cost.subst (w := Sum.elim (fun _ => 0) wUseZ) ?_ (.sample _ _ _ fun s => ?_)
  · rintro (_ | (_ | _ | _) | _) <;> first | exact Cost.ask _ | exact .pure _ _
  · simp only [typed, attempts, Comp.bind]
    split
    · exact .pure _ _
    refine Cost.liftR (((keyGen_bare _).map _).bind (m := 0) ?_)
    rintro ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]

theorem mk₂_decrypts : (mk₂ T).Ends fun o => ∀ k, o.2 = some k → Decrypts k.1.1 := by
  have sub : ∀ {Q Q' α} {R : Q → Type} {R' : Q' → Type} {c : Comp Q R α} {p} (h : ∀ q, Comp Q' R' (R q)),
      c.Ends p → (c.subst h).Ends p := fun h e => by
    induction e with
    | pure a ha => exact .pure _ ha
    | query q _ _ ih => exact Ends.bind' _ ih
    | sample p _ _ ih => exact .sample _ _ ih
  refine sub _ (.sample _ _ fun s => ?_)
  simp only [typed, attempts, Comp.bind]
  split
  · exact .pure _ (by simp)
  refine sub _ (Ends.bind (P := fun o => ∀ k, o.2 = some k → Decrypts k.2)
    ((keyGen_decrypts T.noWrap _).bind fun o h => .pure _ h) ?_)
  rintro ⟨l, _ | ⟨a, k⟩⟩ h
  · exact .pure _ (by simp)
  · refine Ends.bind' _ fun _ => .pure _ fun k' e => ?_
    obtain rfl := Option.some.inj e
    exact h (a, k) rfl

theorem iter_ends {Q β} {R : Q → Type} {mk : Comp Q R β} {p} (h : mk.Ends p) (u) :
    (iter mk u).Ends fun l => l.length = u ∧ ∀ k ∈ l, p k := by
  induction u with
  | zero => exact .pure _ (by simp)
  | succ u ih =>
    refine ih.bind fun l hl => h.bind fun k hk => .pure _ ⟨by simp [hl.1], ?_⟩
    simpa [or_imp, forall_and, hk] using hl.2

theorem phase_support {u} : ∀ o ∈ (phase T u).support, o.1.length = u ∧ Bare o.2 ∧
    ∀ j k, key? o.1 j = some k → Decrypts k.1.1 := fun o ho => by
  rw [phase, keysQ_eq] at ho
  have e := Ends.support (iter_ends (mk₂_decrypts T) u) _ _ o ho
  refine ⟨e.1, Bare.run (by simpa using iter_cost (mk₂_bare T) u) (L := []) rfl o ho, fun j k h => ?_⟩
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  exact e.2 a (List.mem_of_getElem? ha) k h

theorem undec_zero {u} {d : (C.suite N).ServerKey} (hd : Decrypts d) {ks : List (Made C N)}
    (h : ∀ j k, key? ks j = some k → Decrypts k.1.1) {M α}
    (B : Suite.QPrf.Adv (C.suite N) u (RR C N) M α) : B.Cost (weight 0 (wUndec (sks u d ks))) 0 := by
  refine (Cost.zero B).mono_weight ?_
  rintro ((_ | _) | _ | (⟨j, _⟩ | _ | _)) <;> try rfl
  have : Decrypts (sks u d ks j) := by
    unfold sks
    cases e : key? ks j
    exacts [hd, h _ _ e]
  simp [weight, wUndec, this]

end Sylvanite.Final.QPrf
