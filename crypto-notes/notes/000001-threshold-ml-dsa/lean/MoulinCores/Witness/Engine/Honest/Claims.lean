import MoulinCores.Witness.Engine.Honest.Turns
import MoulinCores.Witness.Oracle
import MoulinCores.Witness.Wire.Run.Tally
import Common.Tools.Verify

/-! # The claims on honest runs, and the step from fixed functions to random oracles -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame MoulinCores.Witness
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key}

/-- The first state of the functionality, with the hidden streams `t`. -/
def start (t : F.Dg → F.Sources × F.Values) : (F.setting ∅ C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
variable (c hash) in
/-- Requests for different programs get different names. -/
def Apart : Prop := ∀ k k' g g' salt salt', k ≠ k' → hash (.name (.inl (order c k g salt))) ≠ hash (.name (.inl (order c k' g' salt')))
variable (X c N) in
/-- Key generation and one honest run on the functionality. The result says that the stock verifier accepts the output, and that the message is signed. -/
def signing (a₀ : F.Index) (g : Fin 3 → F.Dg) (msg : Bytes) : Prog (F.setting ∅ C').Both (Both.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← (coordinator X c a₀ g msg).serve (σ := F.Home ∅ C')
      (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N (F.runPorts ∅ C') key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False

/-- **Honest batches pass,** on a frame with no tags. Under fixed functions that give the three requests different names, and for all hidden streams, each signer
passes the pool, the batch of nonces and the batch of attempts, and holds their results. -/
def BatchesPass : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (k : ℕ) (N : Counts) H T hash
  (key : Key) (g : Fin 3 ↪ F.Dg) t, Joined X k → F.tagged = false → 0 < F.most → 1 ≤ N.tries → KeyTest key.2.1 → Apart c hash →
  ∀ r ∈ (lawWith (step X N H T hash key) (ask (.inr (.key default 0)) >>= fun _ => prepare X c g) ({}, start t)).support,
    ∀ j ∈ p.signers c, ∀ n < 3, r.2.1.desk.book.status j n = .passed ∧ (r.2.1.results j n).isSome
/-- **An honest run on the functionality can sign,** beside random oracles and from key generation on. -/
def SignsOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (k : ℕ) (ε : ℝ) (N : Counts)
  (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes), Joined X k → F.tagged = false → F.rings.Ok ε → a₀.val = 0 → 1 ≤ N.tries → 1 ≤ N.tests → (∀ i, ∃ x, p.Inside i x) →
  0 < (func X.profile X.matching).Pr (signing X c N a₀ g msg)

/-! ## From fixed functions to random oracles -/
section Lift
variable {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {g : (z : Z') → V' z}
  {h : (x : Z) → σ → PMF (V x × σ)}
/-- The function `g` answers the second family of calls. -/
def answered (g : (z : Z') → V' z) : (x : Z ⊕ Z') → Prog Z V (Two V V' x) | .inl z => call z | .inr z => pure (g z)
theorem mem_keeps (hg : ∀ z, g z ∈ (ν z).support) (m : Prog (Z ⊕ Z') (Two V V') α) {T : Tab V'} (e : Extends g T) {s : σ} {r}
    (hr : r ∈ (lawWith h (m.via (answered g)) s).support) : ∃ T', ((r.1, T'), r.2) ∈ (lawWith h (m.serve (keeps ν) T) s).support := by
  induction m using Prog.induction_do generalizing T s with
  | hp a => exact ⟨T, by rw [mem_lawWith_pure.1 hr]; exact mem_lawWith_pure.2 rfl⟩
  | hs γ l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr ⊢
    obtain ⟨b, hb, hr⟩ := hr
    exact (ih b e hr).imp fun _ x => ⟨b, hb, x⟩
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call] at hr ⊢
    rcases x with x | x
    · simp only [answered, keeps, bind_map_left, lawWith_call_seq, PMF.mem_support_bind_iff] at hr ⊢
      obtain ⟨b, hb, hr⟩ := hr
      exact (ih b.1 e hr).imp fun _ x => ⟨b, hb, x⟩
    · simp only [answered, keeps, pure_bind] at hr ⊢
      split
      · next v hv => rw [pure_bind, ← e x v hv]; exact ih _ e hr
      · simp only [bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff]
        exact (ih _ e.update hr).imp fun _ y => ⟨g x, hg x, y⟩
theorem mem_aside (hg : ∀ z, g z ∈ (ν z).support) (m : Prog (Z ⊕ Z') (Two V V') α) {s : σ} {r}
    (hr : r ∈ (lawWith h (m.via (answered g)) s).support) : r ∈ (lawWith h (aside ν m) s).support :=
  let ⟨T', x⟩ := mem_keeps hg m (T := fun _ => none) (fun _ _ e => by simp at e) hr
  mem_lawWith_map.2 ⟨_, x, rfl⟩
end Lift

instance (z : Wire.Table F.rings) : Nonempty z.Val := ⟨z.law.support_nonempty.some⟩
theorem mem_unif {α : Type} [Fintype α] [Nonempty α] (a : α) : a ∈ (unif α).support := PMF.mem_support_uniformOfFintype a
theorem law_full {R : Rings p} (T : (z : Wire.Table R) → z.Val) (z) : T z ∈ (Table.law z).support := by
  rcases z with (_ | _ | _) | (_ | _ | _) | _ <;> (rw [Table.law]; exact mem_unif _)
theorem hash_full {G : Setting} (hash : (z : G.Hash) → Hash.Ans G z) (z) : hash z ∈ (Setting.Hash.law G z).support := by
  cases z <;> (rw [Setting.Hash.law]; exact mem_unif _)
theorem plain_eq {α : Type} (m : F.Code (F.setting ∅ C').Both (Both.Ans _) α) :
    (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plain H T m := by
  rw [via_via, plain]; congr 1; funext x
  rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
/-- A signature under some fixed functions gives a positive chance beside random oracles. -/
theorem pos_of_fixed {a₀ g msg t} (hk : key ∈ (ideal Stock.key).support) {r σ}
    (hr : r ∈ (lawWith (step X N H T hash key) (coordinator X c a₀ g msg) ({}, start t)).support) (e : r.1 = some σ)
    (hv : Valid H key.pub.pk msg σ) (hs : msg ∈ r.2.1.desk.book.signed) : 0 < (func X.profile X.matching).Pr (signing X c N a₀ g msg) := by
  have one : ∃ f, (True, f) ∈ (lawWith (host X.profile X.matching hash) (signing X c N a₀ g msg) (start t)).support := by
    refine ⟨r.2.2, mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_⟩
    rw [lawWith_via]
    refine mem_aside (law_full T) _ ?_
    rw [← lawWith_via, plain_eq, plain_bind, show plain H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.mem_support_bind_iff]
    refine ⟨key, hk, ?_⟩
    rw [plain_bind, mem_lawWith_seq]
    refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
    · rw [plain, via_serve, lawWith_serve, PMF.mem_support_map_iff]
      refine ⟨r, ?_, rfl⟩
      convert hr using 3
      funext x s
      cases x <;> rfl
    · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
      simp only [e, plain, via_bind, via_accepts', hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
      exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
  obtain ⟨f, hf⟩ := one
  let k : (c : (F.setting ∅ C').Both) → _ → Prog _ (Hash.Ans _) (Both.Ans _ c × _) :=
    fun | .inl c => user X.profile c | .inr c => adversary X.matching c
  have two : (True, f) ∈ (lazy (Setting.Hash.law _) ((signing X c N a₀ g msg).serve k (start t)) fun _ => none).support := by
    refine lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [Wire.Witness.Run.fixed_serve]
    convert hf using 3
    funext x s
    cases x <;> rfl
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨u, hu, eu⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨(start t, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨u, ?_, congrArg Prod.fst eu⟩⟩
  have : (func X.profile X.matching).answer = under (F.setting ∅ C').oracle.answer k := by
    funext x s; cases x <;> rfl
  rw [this]; exact hu

end MoulinCores.Run.Honest
