import Refine.Nunatak.Proof.Total.Counts
import Refine.Nunatak.Proof.Total.StoreGrow
import Refine.Nunatak.Proof.Total.StoreValid
/-! # keep -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

theorem findNonce_congr {n n' : Note} (h : n.nonces = n'.nonces) : findNonce n = findNonce n' := by
  funext roles id; unfold findNonce; rw [h]
theorem both_specs {α : Type} {f : Result α} {P Q : α → Prop} (h : f ⦃ a => P a ⦄) (h' : f ⦃ a => Q a ⦄) :
    f ⦃ a => P a ∧ Q a ⦄ := by
  obtain ⟨a, e, u⟩ := WP.spec_imp_exists h
  rw [e] at h' ⊢
  exact (WP.spec_ok _).2 ⟨u, (WP.spec_ok _).1 h'⟩

variable [nunatak.Ext]
/-- The marks after a batch is kept have notes and a state of the model. -/
theorem keep_marked {S : List Bytes} {x : nunatak.party.Party} {y : nunatak.engine.Prepared} (h : Marked' S x)
    (count : S.length < 2 ^ 20) (k : Keepable y)
    (role : y.plan.roles.first = x.number ∨ y.plan.roles.second = x.number) (new : bytes y.sid.val ∉ S)
    {U τs} (tags : Tagged y U τs) : nunatak.party.Party.keep x y ⦃ _ x' => Marked' (S ++ [bytes y.sid.val]) x' ⦄ := by
  obtain ⟨c₁, c₂, c₃, -⟩ := h.counts
  obtain ⟨K, p, N, st, T, ⟨o₁, o₂, o₃, o₄⟩, rfl⟩ := h
  obtain ⟨k₁, k₂, k₃, k₄, k₅, -⟩ := k
  obtain ⟨n₁, n₂, -⟩ := T.named
  have nn (id : Name) (u : id ∈ N.names.nonces.map (·.1)) (e : id.1 = bytes y.sid.val) : False := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 u; exact new (e ▸ (o₁ z hz).1)
  have ob : bytes y.sid.val ∉ (N.party p).batches.map (·.1) := fun u => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (T.notes.1 ▸ u)
    exact new (e ▸ n₁ b hb)
  have hv := valid_of_planOk k₁
  obtain ⟨ρ, v, st', i, B, ns, rs, T', P⟩ := prepared_more T hv (by omega) (by omega) (by omega) role k₂ k₃ k₄ k₅ tags.1 tags.2
    new nn (fun id u e => new (e ▸ o₂ id u)) ob fun m u => nn _ (n₂ m u)
  set N' := N.more (bytes y.sid.val) ρ y.plan.fresh.val y.plan.attempts.val.length v
  refine WP.spec_mono (calls_keep T' P) ?_
  rintro ⟨r, x'⟩ ⟨-, -, e, N₂, st₂, Y, -, T₂, -⟩
  have names : N₂.names = N'.names := by
    have run := keep_eq (bytes y.sid.val) y.plan (N'.party p)
    rcases g : (y.plan.old.val.map oldName).mapM (findNonce (N'.party p) y.plan.roles) with err | l <;> rw [g] at run
    · have Y' : Yields K (do let n ← liftExcept (keep (bytes y.sid.val) y.plan (← me p)); change p fun _ => n) N' st'
          (.error err) N' st' := (yields_iff _ _ _ _ _ _ _).2 (by simp [run, Except.map])
      exact congrArg (·.1.2.names) (Prog.ret.inj (Y.symm.trans Y'))
    · have Y' : Yields K (do let n ← liftExcept (keep (bytes y.sid.val) y.plan (← me p)); change p fun _ => n) N' st' (.ok ())
          (N'.upd p fun _ => kept (bytes y.sid.val) y.plan (N'.party p) l) st' :=
        (yields_iff _ _ _ _ _ _ _).2 (by simp [run, Except.map, Notes.upd])
      exact congrArg (·.1.2.names) (Prog.ret.inj (Y.symm.trans Y'))
  have grow {s} (u : s ∈ N.names.batches) : s ∈ N'.names.batches := List.mem_append_left _ u
  have here : bytes y.sid.val ∈ N'.names.batches := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, v₁, -, v₃, -⟩ := plan_valid hv
  refine ⟨K, p, N₂, st₂, T₂, names ▸ ⟨fun z u => ?_, fun z u => ?_, ?_, ?_⟩, by rw [names]; rfl⟩
  · rcases List.mem_append.1 u with u | u
    · exact ⟨grow (o₁ z u).1, (o₁ z u).2⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 u
      exact ⟨here, (List.mem_range.1 hj).trans_le v₁⟩
  · rcases List.mem_append.1 u with u | u
    · exact grow (o₂ z u)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact here
  all_goals simp only [N', Notes.more, List.length_append, List.length_map, List.length_range, List.length_singleton]; omega

/-- keep stores a batch whose old nonces the party holds, and else changes nothing. -/
theorem keep_total {S : List Bytes} {x : nunatak.party.Party} {y : nunatak.engine.Prepared} (h : Marked' S x)
    (rest' : x.preparing = none) (count : S.length < 2 ^ 20) (k : Keepable y)
    (role : y.plan.roles.first = x.number ∨ y.plan.roles.second = x.number) (new : bytes y.sid.val ∉ S) :
    nunatak.party.Party.keep x y ⦃ r x' => match olds x y.plan with
      | .ok _ => r = .Ok () ∧ Stores x y x' ∧ Marked' (S ++ [bytes y.sid.val]) x'
      | .error e => r = .Err e ∧ x' = x ⦄ := by
  have hv := valid_of_planOk k.1
  obtain ⟨c₀, c₁, c₂⟩ : x.batches.val.length ≤ 2 ^ 20 ∧ x.nonces.val.length ≤ 2 ^ 26 ∧ x.attempts.val.length ≤ 2 ^ 26 := by
    have := h.counts; omega
  obtain ⟨U, τs, tags⟩ := k.2.2.2.2.2
  refine WP.spec_mono (both_specs (keep_marked h count k role new tags) (keep_rust x (noteIn x) rfl y U τs hv
    (by rw [tags.2, List.flatMap_def]) tags.1 k.2.1 k.2.2.2.1 c₁ c₂ c₀)) ?_
  rintro ⟨r, x'⟩ both
  have mk := both.1
  have hr := both.2
  clear both
  have run := keep_eq (bytes y.sid.val) y.plan (noteIn x)
  rcases g : (y.plan.old.val.map oldName).mapM (findNonce (noteIn x) y.plan.roles) with err | l <;>
    simp only [olds, g, Except.map, WP.uncurry'_pair] at hr run mk ⊢
  · exact hr
  obtain ⟨rfl, m, rest, tg, en, more, ea, lm, hm⟩ := hr
  refine ⟨rfl, ⟨U, τs, tags, ?_, ?_, tg, ⟨more, ea, ?_, ?_⟩, by rw [rest, idle, ← rest']⟩, mk⟩
  · have a : x'.made = x.made := by rw [← rest]
    have e : noteIn x' = kept (bytes y.sid.val) y.plan (noteIn x) l := by rw [noteIn, m, a]; rfl
    rw [run, e]
  · rw [en, List.map_append, List.map_map]
    congr 1
    exact List.ext_getElem (by simp [k.2.1]) fun j a b => by simp [b]
  · refine List.ext_getElem (by rw [List.length_map, lm, tags.1, k.2.2.2.1]) fun u a b => ?_
    rw [List.getElem_map, (hm u _ (List.getElem?_eq_getElem (by simpa using a))).2.2.1, getElem!_pos y.masked.val u b]
  · refine List.forall₂_iff_get.2 ⟨lm, fun u a b => ?_⟩
    obtain ⟨-, -, -, τ, e, d⟩ := hm u _ (List.getElem?_eq_getElem a)
    obtain rfl : τs[u] = τ := by simpa [b] using e
    exact d

end Refine.Nunatak
