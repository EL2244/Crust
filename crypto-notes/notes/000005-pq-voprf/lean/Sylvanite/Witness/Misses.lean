import Sylvanite.Witness.Fields
import Sylvanite.Witness.OmuTerms
import Sylvanite.Proof.Math.Final.Secure
/-!
The reductions of the claims gain nothing by themselves: for a forger against one key whose list
never has the winning length, the assumption terms are zero.
-/
open ENNReal Function
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme Suite Seeding Bridge
open Sylvanite.Comp hiding pure

section sums
variable {X Y γ α : Type} {RX : X → Type} {RY : Y → Type}

/-- Queries on the right leave the ghost state alone; in `stepR`, those on the left. -/
def stepL (s : ∀ q, RX q → γ → γ → Prop) : ∀ q : X ⊕ Y, SumR RX RY q → γ → γ → Prop
  | .inl q, r, g, g' => s q r g g'
  | .inr _, _, g, g' => g' = g
def stepR (s : ∀ q, RY q → γ → γ → Prop) : ∀ q : X ⊕ Y, SumR RX RY q → γ → γ → Prop
  | .inl _, _, g, g' => g' = g
  | .inr q, r, g, g' => s q r g g'

abbrev Tr₀ {Q : Type} {R : Q → Type} (s : ∀ q, R q → γ → γ → Prop) (P : α → γ → Prop) :=
  Tr (fun _ _ => True) s P

theorem still_always {Q R} {M : Model Q R} {s : ∀ q, RY q → γ → γ → Prop} {c : M.Prog α}
    {P : α → Prop} (h : Always P c) (g) :
    Tr₀ (stepR s) (fun a g' => g' = g ∧ P a) (alone (RG := RY) c) g := by
  induction c with
  | pure a => exact ⟨rfl, h⟩
  | query q k ih => exact And.intro trivial fun r g' (e : g' = g) => e ▸ ih r (h r)
  | sample p k ih => exact fun b m => ih b (h b m)

theorem still_alone {Q R} {M : Model Q R} {s : ∀ q, RY q → γ → γ → Prop} (c : M.Prog α) (g) :
    Tr₀ (stepR s) (fun _ g' => g' = g) (alone (RG := RY) c) g :=
  (still_always (.of_forall (P := fun _ => True) (fun _ => trivial) c) g).mono fun _ _ e => e.1
end sums

variable {S : Suite}

/-- The counter of the typed game. -/
def typedStep : ∀ q : S.OQ, S.OR q → (S.H.Tag → ℕ) → (S.H.Tag → ℕ) → Prop
  | .eval t _, r, g, g' => g' = if r.isSome then update g t (g t + 1) else g
  | _, _, g, g' => g' = g

theorem always_ext {α} {P : α → (S.H.Tag → ℕ) → Prop} {c : Comp S.OQ S.OR α} (ext k) (s : S.ExtState)
    (h : Tr₀ typedStep P c s.cnt) : Always (fun o => P o.1 o.2.cnt) (c.sim (S.extOracle ext k) s) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  induction c generalizing s with
  | pure a => exact h
  | sample p c ih => exact fun b m => ih b s (h b m)
  | query q c ih =>
    refine Always.bind (P := fun o => typedStep q o.1 s.cnt o.2.cnt) ?_ fun o e => ih _ _ (h.2 _ _ e)
    cases q with
    | hash q => exact (any _).map fun _ _ => rfl
    | check t x y => exact (any _).map fun _ _ => rfl
    | eval t r =>
      refine (any _).bind fun ⟨oh, L⟩ _ => ?_
      cases oh; · exact rfl
      refine (any _).bind fun ⟨b, L⟩ _ => ?_
      cases b; · exact rfl
      exact (any _).bind fun _ _ => (any _).bind fun _ _ => rfl

variable {Z : Seeding S} {α : Type} {P : α → (S.H.Tag → ℕ) → Prop}

theorem tr_omuSim {c : Comp (S.OQ ⊕ Z.XQ) (SumR S.OR Z.XR) α} {g}
    (h : Tr₀ (stepL typedStep) P c g) (t) : Tr₀ typedStep P (Prod.fst <$> c.sim omuSim t) g := by
  have via : ∀ {β} (c : S.M β) g, Tr₀ typedStep (fun _ g' => g' = g) (c.subst viaO) g :=
    fun c g => Tr.still (h := viaO) (fun _ => And.intro trivial fun _ _ e => e) c
  refine (Tr.sim (I := fun _ g g' => g' = g) ?_ h rfl).map fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (q | x) t g _ - rfl
  · cases q with
    | hash q => exact (via _ _).mono fun _ _ e => ⟨_, rfl, e⟩
    | _ => exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩
  · exact (via _ _).mono fun _ _ e => ⟨_, rfl, e⟩

theorem still_toOmu (q : Z.Q) (g) :
    Tr₀ (stepL typedStep) (fun _ g' => g' = g) (toOmu q) g := by
  cases q <;> exact And.intro trivial fun _ _ e => e

theorem tr_raise {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)
    {c : Comp (Bq ⊕ (S.OQ ⊕ Z.XQ)) (SumR (RB Bq A) (SumR S.OR Z.XR)) α} {g}
    (h : Tr₀ (stepR (stepL typedStep)) P c g) (t) :
    Tr₀ (stepL typedStep) P (Prod.fst <$> c.sim (raiseStr β toOmu) t) g := by
  refine (Tr.sim (I := fun _ g g' => g' = g) ?_ h rfl).map fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (b | q) t g _ - rfl
  · exact (Tr.still (fun q => still_toOmu q _) _).mono fun _ _ e => ⟨_, rfl, e⟩
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩

section suite
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem tr_toByte {α} {P' : α → ((C.suite N).H.Tag → ℕ) → Prop}
    {c : Comp ((Empty ⊕ TQ C N) ⊕ (C.suite N).OQ) (SumR (SumR Empty.elim (TR C N)) (C.suite N).OR) α}
    {g} (h : Tr₀ (stepR typedStep) P' c g) :
    Tr₀ (stepR (stepL typedStep)) P' (c.subst toByte) g := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro ((e | b | q) | q) g _ - rfl
  · exact e.elim
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · rcases q with q | q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩

variable (D : Data C N) {M : Model (TQ C N) (TR C N)}

theorem of_partialInv {α β} {f : α → β} {b a} (h : partialInv f b = some a) : f a = b := by
  unfold partialInv at h; split at h
  · cases h; exact Classical.choose_spec ‹_›
  · cases h

theorem mem_of_lookup {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

/-- The counter of the one-key game. -/
def oneStep : ∀ q : One, q.srv.Ans ℕ → (Bytes → ℕ) → (Bytes → ℕ) → Prop :=
  fun q => countStep (M := M) (Parses D) (.inr q.srv)

theorem tr_cached (hW : Injective D.W.tag) {α} {P' : α → (Bytes → ℕ) → Prop}
    {c : M.Adv One (fun q => q.srv.Ans ℕ) α} (h : Tr₀ (stepR (oneStep (M := M) D)) P' c 0) (k pk) :
    Tr₀ (stepR typedStep) (fun o g₁ => ∃ g, P' o.1 g ∧ ∀ t, g (D.W.tag t) = g₁ t)
      (wrap (cached D.W k pk) c []) 0 := by
  refine (Tr.sim (I := fun (c : Cache) g g₁ => (∀ t, g (D.W.tag t) = g₁ t) ∧ ∀ e ∈ c, 0 < g e.1.1)
    ?_ h ⟨fun _ => rfl, by simp⟩).mono fun _ _ ⟨g, a, e⟩ => ⟨g, a, e.1⟩
  rintro (q | q) c g g₁ - ⟨e, hc⟩
  · exact (still_alone _ _).map fun _ _ x => ⟨g, rfl, x ▸ e, hc⟩
  cases q with
  | upkeep => exact ⟨g, rfl, e, hc⟩
  | check t x y =>
    simp only [cached]; split
    · exact And.intro trivial fun _ g' (x : g' = g₁) => Exists.intro g ⟨rfl, x ▸ e, hc⟩
    · exact ⟨g, rfl, e, hc⟩
  | eval info req =>
    simp only [cached]; split; swap
    · exact ⟨g, by simp [stepR, oneStep, One.srv, countStep], e, hc⟩
    rename_i t r ht hr
    have ok : Parses D req := by simp [Parses, hr]
    split
    · rename_i y hy
      have := hc _ (mem_of_lookup hy)
      refine (still_alone _ _).map fun b _ x => ⟨g, ?_, x ▸ e, hc⟩
      cases b <;> simp [stepR, oneStep, One.srv, countStep, ok, this]
    · refine And.intro trivial fun o g' (x : typedStep (.eval t r) o g₁ g') => ?_
      show ∃ _, _
      cases o with
      | none => exact ⟨g, by simp [stepR, oneStep, One.srv, countStep], x ▸ e, hc⟩
      | some y =>
        obtain rfl := of_partialInv ht
        obtain rfl : g' = update g₁ t (g₁ t + 1) := x
        refine ⟨update g (D.W.tag t) (g (D.W.tag t) + 1), ?_, fun t' => ?_, fun a m => ?_⟩
        · simp [stepR, oneStep, One.srv, countStep, ok]
        · by_cases a : t' = t
          · simp [a, e]
          · simp [a, hW.ne a, e]
        · by_cases b : a.1.1 = D.W.tag t
          · simp [b]
          · simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
              List.mem_cons] at m
            rcases m with rfl | m
            exacts [absurd rfl b, by simpa [b] using hc a m]

theorem not_oneMore {f : Bytes × List (Bytes × Bytes)} {g : Bytes → ℕ} {g₁}
    (h : f.2.length ≠ g f.1 * P.nMain + 1) (e : ∀ t, g (D.W.tag t) = g₁ t) (t₀) (d : Bytes → (C.suite N).H.Out) :
    ¬ (C.suite N).OneMore g₁ (parseFg D.W t₀ (f.1, f.2.map fun io => (io.1, d io.2))) := by
  unfold parseFg; split
  · rename_i x
    obtain ⟨a, b⟩ := Prod.mk.inj x.choose_spec
    generalize x.choose = y at *
    have l := congrArg List.length b
    simp only [List.length_map] at l
    exact fun m => h (by rw [l, m.1, a, e]; rfl)
  · exact fun m => by simpa using m.1

end suite

section guess
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

theorem servers_keys (q : Srv) (s : S.Servers) (h : s.keys ≠ [] ∨ ∀ src, q ≠ .key src) :
    Always (fun o => o.2.keys[0]? = s.keys[0]? ∧ (s.keys ≠ [] → o.2.keys ≠ [])) (S.servers q s) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  have hk : ∀ {β} i (d : β) c, Always (fun o => o.2 = s) (S.onKey s i d c) := fun i d c => by
    unfold onKey; split
    exacts [(any _).map fun _ _ => rfl, rfl]
  have hk' : ∀ {β} i (d : β) c, Always
      (fun o => o.2.keys[0]? = s.keys[0]? ∧ (s.keys ≠ [] → o.2.keys ≠ [])) (S.onKey s i d c) :=
    fun i d c => by simpa using (hk i d c).map (f := id) fun o e => by simp [e]
  cases q with
  | key src =>
    have ne := h.resolve_right fun e => e src rfl
    refine Always.bind (P := fun o => o.2.keys = s.keys) ?_ fun ⟨o, s'⟩ e => ?_
    · rcases src with _ | ⟨j, l⟩
      · exact (any _).map fun _ _ => rfl
      · simp only [newSeed]; split
        exacts [rfl, (any _).bind fun _ _ => (any _).bind fun _ _ => rfl]
    · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil ne
      dsimp only at e
      cases o
      · show _ ∧ _; simp [e, hl]
      · exact (any _).bind fun _ _ => show _ ∧ _ by simp [e, hl]
  | start i t xs => exact (hk ..).bind fun ⟨_, _⟩ e => show _ ∧ _ by dsimp only at e; simp [e]
  | finish j r =>
    simp only [servers]; split
    exacts [(any _).map fun _ _ => ⟨rfl, id⟩, ⟨rfl, id⟩]
  | _ => simp only [servers]; exact hk' ..

theorem servers_step {ok} (q : Srv) (s : S.Servers) (hs : s.keys[0]?.join = none) (g) :
    Always (fun o => countStep (M := M) ok (.inr q) o.1 g g) (S.servers q s) := by
  cases q with
  | eval i t r =>
    by_cases e : i = 0
    · subst e
      simp only [servers, onKey]; split
      · simp_all
      · simp [pure_def, Always, countStep]
    · exact .of_forall (fun o => by simp [countStep, e]) _
  | _ => exact .of_forall (fun o => rfl) _

theorem Always.and {α} {P P' : α → Prop} {c : Comp Q R α} (h : Always P c) (h' : Always P' c) :
    Always (fun a => P a ∧ P' a) c := by
  induction c with
  | pure a => exact ⟨h, h'⟩
  | query q k ih => exact fun r => ih r (h r) (h' r)
  | sample p k ih => exact fun b m => ih b (h b m) (h' b m)

theorem tr_others {ok α} {P : α → (Bytes → ℕ) → Prop} {A : M.Adv Srv (Srv.Ans Leak) α} {g}
    (h : Tr₀ (countStep ok) P A g) (k) :
    Tr₀ (stepR fun q : One => countStep (M := M) ok (.inr q.srv)) (fun o => P o.1)
      (wrap (S.others 0 k) A ({}, false)) g := by
  refine (Tr.sim (I := fun (s : S.Servers × Bool) g g' => g' = g ∧ s.1.keys[0]?.join = none)
    ?_ h ⟨rfl, rfl⟩).mono fun _ _ ⟨_, a, e, _⟩ => e ▸ a
  rintro (q | q) s g g₁ - ⟨e, hs⟩
  · exact (still_alone (M := M) _ _).map fun _ _ x => ⟨_, rfl, x.trans e, hs⟩
  subst g₁
  have own : (s.1.keys ≠ [] ∨ ∀ src, q ≠ .key src) →
      Tr₀ (stepR fun q : One => countStep (M := M) ok (.inr q.srv)) (fun o g₂ => ∃ g',
        countStep (M := M) ok (.inr q) o.1 g g' ∧ g₂ = g' ∧ o.2.1.keys[0]?.join = none)
        (S.ownCall q s) g := fun a =>
    (still_always (M := M) (((servers_keys S q s.1 a).and (servers_step S q s.1 hs g)).subst _) _).map
      fun o _ x => ⟨g, x.2.2, x.1, x.2.1.1 ▸ hs⟩
  cases q with
  | key src =>
    simp only [others]; split
    · exact own (.inl fun e => by simp_all)
    · refine (still_always (M := M) (P := fun o => o.2.keys = s.1.keys) (Always.subst ?_ _) _).map
        fun o _ x => ⟨g, rfl, x.1, by simp_all⟩
      rcases src with _ | ⟨j, l⟩
      · exact (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).map fun _ _ => rfl
      · simp only [newSeed]; split
        · exact rfl
        · exact (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ =>
            (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ => rfl
  | eval j t r =>
    simp only [others]; split
    · obtain rfl : j = 0 := And.left ‹_›
      exact And.intro trivial fun _ _ x => Exists.intro _ ⟨x, rfl, hs⟩
    · exact own (.inr nofun)
  | check j t x y =>
    simp only [others]; split
    · exact And.intro trivial fun _ _ x => Exists.intro _ ⟨x, rfl, hs⟩
    · exact own (.inr nofun)
  | upkeep j =>
    simp only [others]; split
    · exact And.intro trivial fun _ _ x => Exists.intro _ ⟨x, rfl, hs⟩
    · exact own (.inr nofun)
  | _ => exact own (.inr nofun)

end guess

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)
  [Nonempty (Fin (C.suite N).P.m)]

/-- The terms vanish for a forger on strings and typed queries whose list never has the winning length, at a bound of
one key. -/
theorem manyKeys_zero (hW : Injective D.W.tag) (e : (C.suite N).η = Consts.cbdElt P)
    {F : (Rom.via D.β.lower).Adv Srv (Srv.Ans ℕ) Forgery} (h : Misses (Parses D) P.nMain F) :
    assumed (against (setup₀ D)
      (manyKeys D.β.lower (typed D.W (attempts D.W) D.Good) D.base 1 F)) = 0 := by
  rw [assumed_eq e, hard_eq_zero _ fun k L => ?_]
  refine always_ext (P := fun f g => ¬ (C.suite N).OneMore g f) _ _ _ ?_
  refine (Tr.still (h := viaO) (g := 0) (fun _ => And.intro trivial fun _ _ e => e) _).bind ?_
  rintro t _ rfl
  refine tr_omuSim (tr_raise _ (tr_toByte
    ((still_alone (M := Rom.via D.β.lower) _ _).bind ?_)) _) _
  rintro ck _ rfl
  refine (tr_cached D hW (P' := fun f g => f.2.length ≠ g f.1 * P.nMain + 1) ?_ _ _).map
    fun o _ ⟨_, a, b⟩ => not_oneMore D a b _ fun y => (partialInv encD y).getD (default : Digest)
  refine fun i _ => ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (tr_others _ h _).map fun _ _ a => a

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem Misses.reduced {ok n} {A : Rom.Adv Srv (Srv.Ans ℕ) Forgery} (h : Misses ok n A) :
    Misses ok n (typedAdv D.β.lower (ownSpare (seeing (Srv.relabel id) A))) := by
  have a : Misses ok n (seeing (Srv.relabel id) A) := by
    refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
    rintro (q | q) g _ - rfl
    · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
    · cases q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩
  have b : Misses ok n (ownSpare (seeing (Srv.relabel id) A)) := by
    refine (Tr.sim (I := fun _ g g' => g' = g) ?_ a rfl).map fun _ _ ⟨_, a, e⟩ => e ▸ a
    rintro ((q | q) | q) L g _ - rfl
    · exact q.elim
    · dsimp only; split
      · exact fun _ _ => Exists.intro _ ⟨rfl, rfl⟩
      · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
    · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩
  refine (Tr.subst (I := fun g g' => g' = g) ?_ b rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro ((q | q) | q) g _ - rfl
  · exact q.elim
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · cases q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩

/-- **The assumption terms of the one-more bound for one key are zero** for a forger whose list never has the winning
length. -/
theorem misses_zero (hW : Injective D.W.tag) (e : (C.suite N).η = Consts.cbdElt P)
    {A : Rom.Adv Srv (Srv.Ans ℕ) Forgery} (h : Misses (Parses D) P.nMain A) :
    assumed (against (setup₀ D) ((red₀ D).omu 1 A)) = 0 :=
  manyKeys_zero D hW e (h.reduced D)

end Sylvanite.Witness
