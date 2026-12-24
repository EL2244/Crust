import Sylvanite.Proof.Math.Passwords.ArgonDefs
import Sylvanite.Proof.Math.Passwords.RaidIdealA
import Sylvanite.Proof.Math.Passwords.Bridge
/-! Envelope cells when Argon2id and the second function are fixed. -/
open ENNReal
namespace Sylvanite

theorem Bis.tk {Q σ α β : Type} {R : Q → Type} {Ψ : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β} (h : Bis Ψ c c')
    {note : Q → σ → σ} {Φ : β → σ → Prop} {s} (ht : Comp.Tk note Φ c' s) :
    Comp.Tk note (fun a s => ∃ b, Ψ a b ∧ Φ b s) c s := by
  induction h generalizing s with
  | pure e => exact ⟨_, e, ht⟩
  | query q _ ih => exact fun r => ih r (ht r)
  | sample p _ ih => exact fun b hb => ih b (ht b hb)

theorem Bis.scost {Q α β : Type} {R : Q → Type} {Ψ : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β} (h : Bis Ψ c c')
    {w n} (ht : Comp.SCost w c' n) : Comp.SCost w c n := by
  induction h generalizing n with
  | pure e => trivial
  | query q _ ih => exact ⟨ht.1, fun r e => ih r (ht.2 r e)⟩
  | sample p _ ih => exact fun b hb => ih b (ht b hb)

namespace Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp Privacy
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {β : Type} {L : Loss} (φA : Arg → O) (φF : Triple → O)

variable (ob) in
/-- The string for rw, keyed with the value `m` of the point. -/
def ins₃ (r : (Nm × Bytes) × Bytes) (m : O) : Bytes :=
  domain ++ frame "rw" [r.1.1.1, r.1.1.2.1, r.1.1.2.2.1.1.bytes, r.1.1.2.2.2, r.1.2, r.2,
    ob (m + φA (r.1.1.2.2.1.1, r.1.1.2.2.2, r.2))]

omit [Fintype O] [Nonempty O] in
theorem ins₃_inj (hi : Function.Injective ob) (r m r' m') (h : ins₃ ob φA r m = ins₃ ob φA r' m') :
    r = r' ∧ ob m = ob m' := by
  obtain ⟨⟨⟨k, t, ⟨c, hc⟩, s⟩, x⟩, y⟩ := r
  obtain ⟨⟨⟨k', t', ⟨c', hc'⟩, s'⟩, x'⟩, y'⟩ := r'
  have := frame_same.1 (List.append_cancel_left h)
  simp only [List.cons.injEq] at this
  obtain ⟨rfl, rfl, e, rfl, rfl, rfl, e', -⟩ := this
  cases Stretch.bytes_inj hc hc' e
  exact ⟨rfl, congrArg ob (add_right_cancel (hi e'))⟩

abbrev U₃ := Triple × ((Nm × Bytes) × Bytes)
instance : DecidableEq U₃ := inferInstance
instance : DecidableEq (U₃ × Z) := inferInstance
variable (ob) in
def up (u : U₂) : U₃ := (u.1, u.2, ob (φF u.1))

variable (ef ob blank) in
noncomputable def envFix : ∀ q : EnvQ, (ef.model blank).Adv ℕ (fun _ => Block) (EnvR q)
  | .inl (u, _, z) => do
    let m ← alone (hon (Comp.ask (R := RX O) (.inr (.own u.1.1, u.1.2))))
    let rw ← blk _ (ins₃ ob φA (up ob φF u).2 m)
    blk _ (ins₂ z rw)
  | .inr k => Model.call (RG := fun _ => Block) k

variable (ob) in
def upQ : (U₂ × Z) ⊕ ℕ → (U₃ × Z) ⊕ ℕ := Sum.map (Prod.map (up ob φF) id) id
variable (ob) in
noncomputable abbrev m₀ (c : MA ef blank β) : (ef.model blank).Adv ((U₃ × Z) ⊕ ℕ) (SumR (fun _ => Block) fun _ => Block) β :=
  via (fun | .inl (u, _, z) => Model.call (RG := SumR (fun _ => Block) fun _ => Block) (.inl (up ob φF u, z))
           | .inr k => Model.call (RG := SumR (fun _ => Block) fun _ => Block) (.inr k)) c
variable (ob) in
noncomputable abbrev m₁ (c : MA ef blank β) : (ef.model blank).Adv (U₃ ⊕ ℕ) (SumR (fun _ => Block) fun _ => Block) β :=
  (m₀ ob φF c).subst (keyed _ ins₂)
variable (ob) in
noncomputable abbrev m₂ (c : MA ef blank β) : (ef.model blank).Adv (Triple ⊕ ℕ) (SumR (fun _ => O) fun _ => Block) β :=
  (m₁ ob φF c).subst (keyed _ (ins₃ ob φA))

theorem fix_eq (c : MA ef blank β) :
    via (envFix ef ob blank φA φF) c = via (hidden ef blank pt) (m₂ ob φA φF c) := by
  simp only [via, m₂, m₁, m₀, subst_subst]
  congr 1; funext q
  rcases q with q | ⟨u, n, z⟩ | e
  · rfl
  · rfl
  · rfl

omit [AddCommGroup O] in
theorem m₀_eq (c : MA ef blank β) : runP _ (m₀ ob φF c) = runP _ (lv₀ c) := by
  rw [← reindex (ι := upQ ob φF) (RP' := SumR (fun _ => Block) fun _ => Block) ?_
    (fun | .inl _ => id | .inr _ => id) ?_ (lv₀ c)]
  · simp only [via, m₀, lv₀, subst_subst]
    congr 2; funext q
    rcases q with q | ⟨u, n, z⟩ | e
    · rfl
    · rfl
    · rfl
  · refine Function.Injective.sumMap (Function.Injective.prodMap (fun a b e => ?_) Function.injective_id) Function.injective_id
    simp only [up, Prod.mk.injEq] at e; exact Prod.ext e.1 e.2.1
  · rintro (_ | e); exacts [PMF.map_id _, PMF.map_id _]

theorem keys_fix (hL : Laws (ef.model blank) L) (hi : Function.Injective ob)
    (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits))
    {c : MA ef blank β} {T N : ℕ} (hT : SCost wH c T) (hN : SCost wN c N) :
    Close (2 * L.keys T N (1 / 2 ^ num(digestBits))) (runP _ (m₂ ob φA φF c)) (runP _ (m₀ ob φF c)) := by
  have a1 : SCost (Sum.elim (Sum.elim (ef.model blank).cost fun _ => 1) fun _ => 0) (m₁ ob φF c) T := by
    simp only [m₁, m₀, via, subst_subst]
    refine SP.subst ?_ hT
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have a2 : SCost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) (m₁ ob φF c) N := by
    simp only [m₁, m₀, via, subst_subst]
    refine SP.subst ?_ hN
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have b1 : SCost (Sum.elim (Sum.elim (ef.model blank).cost fun _ => 1) fun _ => 0) (m₀ ob φF c) T := by
    refine SP.subst ?_ hT
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have b2 : SCost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) (m₀ ob φF c) N := by
    refine SP.subst ?_ hN
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have k1 := hL.keys (ins₃ ob φA) ob _ (ins₃_inj φA hi) reg (m₁ ob φF c).prune T N a1.prune a2.prune
  have k2 := hL.keys ins₂ (first num(digestBytes)) (1 / 2 ^ num(digestBits)) ins₂_inj (fun k => by simpa using pr_first (n := num(digestBytes)) (by decide) k)
    (m₀ ob φF c).prune T N b1.prune b2.prune
  rw [runP_subst_prune, runP_prune] at k1 k2
  rw [two_mul]
  exact k1.trans k2

theorem ideal_fix (hL : Laws (ef.model blank) L) (hi : Function.Injective ob)
    (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits))
    {c : MA ef blank β} {T N : ℕ} (hT : SCost wH c T) (hN : SCost wN c N) {good : β → Prop}
    (hc : Tk (markPt ef blank) (fun a s => Matched s.1 ∧ (good a → ∀ j ∈ s.1, ¬ s.2 (pt j.1.1))) c ([], fun _ => False))
    (E : β → Prop) :
    let ε := 2 * L.keys T N (1 / 2 ^ num(digestBits))
    let R := runP _ (via (envFix ef ob blank φA φF) c)
    Pr (runIdeal ef blank c) (fun o => E o ∧ good o) ≤ Pr R (fun o => E o ∧ good o) + ε ∧
    Pr R E ≤ Pr (runIdeal ef blank c) (fun o => E o ∨ ¬ good o) + ε := by
  intro ε R
  have ren : runP _ (lv₀ c) = runIdeal ef blank c := by
    refine rename_arg (RZ := fun _ : Z => Block) ?_
    refine (hc.all (fun s l => s.1 = l) ?_ rfl).mono fun o ⟨s, h, e⟩ => e ▸ h.1
    rintro ((e | x | p) | q | e) s _ rfl <;> exact All.map (All.ask fun _ => rfl)
  have al : ∀ F : β → Prop, Pr R (fun o => F o ∧ good o) =
      Pr (runP _ (m₂ ob φA φF c)) fun o => F o ∧ good o := fun F => by
    simp only [R]
    rw [fix_eq]
    refine alias_eq (fun a b e => ?_) ?_ F
    · simp only [pt, Prod.mk.injEq, Index.own.injEq] at e; exact Prod.ext e.1 e.2
    · simp only [track, m₂, m₁, m₀, via, subst_subst, sim_subst]
      refine (hc.all (fun s t => s.1.map (·.1.1) = t.1 ∧ s.2 = t.2) ?_ ⟨rfl, rfl⟩).mono ?_
      · rintro ((e | x | p) | q | e) s ⟨_, _⟩ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .query _ _ fun _ => .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
      · rintro o ⟨s, h, e, e'⟩ g j hj
        rw [← e] at hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
        exact e' ▸ h.2 g i hi
  have cl := keys_fix φA φF hL hi reg hT hN
  rw [m₀_eq, ren] at cl
  refine ⟨(cl _).2.trans_eq (by rw [al E]), ?_⟩
  have h1 := (cl fun o => ¬ E o ∧ good o).2
  rw [← al] at h1
  set I := runIdeal ef blank c
  have e1 : Pr R E + Pr R (fun o => ¬ E o ∧ good o) ≤ 1 :=
    (add_le_add le_rfl (Pr_mono R fun _ _ h => h.1)).trans_eq (Pr_add_not R E)
  have e2 : 1 ≤ Pr I (fun o => E o ∨ ¬ good o) + Pr I fun o => ¬ E o ∧ good o :=
    (Pr_add_not I _).ge.trans (add_le_add le_rfl (Pr_mono I fun _ _ h => by tauto))
  refine (ENNReal.add_le_add_iff_right (a := Pr R fun o => ¬ E o ∧ good o)
    (ne_top_of_le_ne_top one_ne_top (le_add_self.trans e1))).1 (e1.trans (e2.trans ?_))
  exact (add_le_add le_rfl h1).trans_eq (by ring)

/-! ### The programs on cells with both functions fixed -/
section
variable {P : Type} {RP : P → Type}
noncomputable abbrev fixBoth (c : CA ef blank RP β) : (ef.model blank).Adv P RP β :=
  via (fixP (RP := fun _ : Triple => O) φF) (via (fixP (RP := fun _ : Arg => O) φA) c)

theorem both_readF (l : List (Entry O)) : ∃ φ, fixBoth φA φF (readF ef blank (RP := RP) l) = Comp.pure φ ∧
    ∀ u, .inr u ∈ l → φ u.1 = φF u.1 := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons e l ih =>
    obtain ⟨φ, e₁, e₂⟩ := ih
    rcases e with e | u
    · exact ⟨φ, e₁, by simpa using e₂⟩
    · refine ⟨Function.update φ u.1 (φF u.1), ?_, fun u' m => ?_⟩
      · simp only [fixBoth, via, subst_subst] at e₁ ⊢
        simp only [readF, subst_bind, subst_map, e₁]; rfl
      · by_cases k : u'.1 = u.1
        · rw [k, Function.update_self]
        · rw [Function.update_of_ne k]
          exact e₂ _ ((List.mem_cons.1 m).resolve_left fun x => k (by cases x; rfl))

omit [Fintype O] [Nonempty O] [AddCommGroup O] in
theorem clash_congr {φ φ' : Triple → O} {l : List (Entry O)} (h : ∀ u, .inr u ∈ l → φ u.1 = φ' u.1) :
    Clash ob φ l = Clash ob φ' l := by
  have : ∀ e ∈ l, e.name ob φ = e.name ob φ' := by
    rintro (e | u) m; exacts [rfl, congrArg (argOf ob u) (h u m)]
  refine propext (exists_congr fun e => and_congr_right fun m => exists_congr fun e' => and_congr_right fun m' => ?_)
  rw [this e m, this e' m']

variable (ob) in
/-- The program with its flag. -/
noncomputable def marked (c : MA ef blank β) : MA ef blank (β × Prop) :=
  (fun o => (o.1, Clash ob φF o.2)) <$> (logC ef blank c).subst (res ef blank φA φF true)

theorem fix_flagged (env : ∀ q : EnvQ, TA ef blank RP (EnvR q)) (c : MA ef blank β) :
    fixBoth φA φF (flagged ef ob blank env c) =
      via (fun q => fixBoth φA φF (via (always ef blank) (env q))) (marked ob φA φF c) := by
  have e : ∀ o : β × List (Entry O), fixBoth φA φF ((fun φ => (o.1, Clash ob φ o.2)) <$> readF ef blank (RP := RP) o.2) =
      Comp.pure (o.1, Clash ob φF o.2) := fun o => by
    obtain ⟨φ, e₁, e₂⟩ := both_readF (ef := ef) (blank := blank) (RP := RP) φA φF o.2
    simp only [fixBoth, via, subst_map] at e₁ ⊢
    rw [e₁, ← clash_congr e₂]; rfl
  simp only [fixBoth, via, subst_subst, subst_map] at e
  simp only [fixBoth, via, flagged, marked, subst_bind, subst_map, subst_subst, e]
  rw [Comp.map_def]
  congr 2; funext q
  rcases q with (e | x | p) | q
  · rfl
  · rfl
  · simp only [cells, res]
    rcases dec (O := O) p with _ | t | ⟨a, l, m⟩ | p <;> rfl
  · simp only [cells, res, subst_ask]
end

end Pw.Raid.Argon
end Sylvanite
