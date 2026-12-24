import Proof.Sharing
/-! The game of Appendix F: each form passes, each term of the bound is needed, and weakened rules lose. -/
open Sylvanite
namespace Upgrade.Sharing.Witness

def fill (n : ℕ) (b : UInt8) : Fixed n := ⟨List.replicate n b, by simp⟩
def coin (b : UInt8) : Prevout := ⟨fill 36 b, fill 8 1, ⟨[], by simp⟩, fill 4 0⟩
def pay : Output := ⟨fill 8 1, ⟨[], by simp⟩⟩

/-- Two inputs with the arguments `a` and `b`, each followed by a script and a control block. -/
def tx (a b : List Bytes) : Tx :=
  ⟨fill 4 2, fill 4 0, [⟨coin 0, a ++ [[], [0xc2]]⟩, ⟨coin 1, b ++ [[], [0xc2]]⟩], [pay]⟩

def desc (kind : UInt8) (i : Fin 2) : Desc :=
  ⟨kind, fill 4 2, fill 4 0, .inl ([coin 0, coin 1], i.castLE (by norm_num)), [pay], none, 0xc2, ⟨[], by simp⟩, fill 4 255⟩

/-- `SIGHASH_ALL` in the three forms. -/
def All (k : UInt8) : Prop := k = 0x01 ∨ k = 0x11 ∨ k = 0x21

theorem fits {k} (h : All k) (i) : (desc k i).Fits := by
  rcases h with rfl | rfl | rfl <;> simp [Desc.Fits, desc, Allowed, flags] <;> decide

theorem describes {k} (h : All k) (i : Fin 2) (a b) : Describes (desc k i) (tx a b) i := by
  refine ⟨fits h i, rfl, rfl, ?_⟩
  have : k &&& 3 ≠ 3 := by rcases h with rfl | rfl | rfl <;> decide
  fin_cases i <;> simp [tx, desc, parts, this] <;> decide

theorem desc_inj {k k' i j} (h : desc k i = desc k' j) : k = k' ∧ i = j := by
  simpa [desc, Fin.ext_iff] using h

theorem opens {ρ : Record} (h : ρ.list.length < 2 ^ 8) (h' : ρ.sig.length < 2 ^ 16) : Opens (ρ.bytes 0x11) ρ [] :=
  ⟨h, h', 0x11, by unfold Allowed; decide, by decide, by simp⟩

/-- A reference to element `k` of input 0. -/
def ref (k : UInt8) : Bytes := [0x21, 0, 0, k, 0]

theorem refers {ρ : Record} {t : Tx} {k : UInt8} {e rest} (h : t.element 0 k.toNat = some e) (o : Opens e ρ rest) :
    Presents t (ref k) (.inr ρ) := .inr ⟨by decide, rfl, e, by simpa [num] using h, rest, o⟩

variable (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop)
def alice : Key := fill 48 0
def thief : Key := fill 48 1

/-- A valid signature passes as an ordinary argument, and a valid record passes directly and by reference. -/
theorem forms_pass (σ σ' : Bytes) (l : σ'.length < 2 ^ 16) (v : verify alice (sighash sha (desc 1 0)) σ) :
    let ρ : Record := ⟨alice, [sighash sha (desc 0x11 0), sighash sha (desc 0x21 1)], σ'⟩
    verify alice (listHash sha alice ρ.list) σ' →
    Check.Passes sha verify ⟨tx [1 :: σ] [], 0, alice, desc 1 0, 1 :: σ⟩ (.inl σ) ∧
    Check.Passes sha verify ⟨tx [ρ.bytes 0x11] [ref 0], 0, alice, desc 0x11 0, ρ.bytes 0x11⟩ (.inr ρ) ∧
    Check.Passes sha verify ⟨tx [ρ.bytes 0x11] [ref 0], 1, alice, desc 0x21 1, ref 0⟩ (.inr ρ) := fun v' =>
  ⟨⟨describes (by simp [All]) 0 _ _, rfl, ⟨by decide, rfl⟩, v⟩,
    ⟨describes (by simp [All]) 0 _ _, rfl, .inl (opens (by simp) l), rfl, by simp, v'⟩,
    describes (by simp [All]) 1 _ _, rfl, refers rfl (opens (by simp) l), rfl, by simp, v'⟩

/-! ### Attackers -/

/-- Keys that sign deterministically. Only Alice's is guarded. -/
noncomputable def world (sign : Key → Digest → Bytes) : World Empty fun _ => Unit where
  State := Unit
  start := PMF.pure ()
  answer | .inr x, _ => PMF.pure (some (sign x.1 x.2), ())
  guarded _ K := K = alice

/-- One request for a record on `ds` under `K`. Input `i` then carries the record under Alice's key, with the type `0x11`. -/
def once (hash : Desc → Digest) (K : Key) (ds : List Desc) (i : Fin 2) : Attacker Empty fun _ => Unit :=
  .query (.inr (K, .record ds)) fun σ =>
    let ρ : Record := ⟨K, ds.map hash, σ.getD []⟩
    .pure (⟨tx [ρ.bytes 0x11] [ρ.bytes 0x11], i, alice, desc 0x11 i, ρ.bytes 0x11⟩, .inr ρ)

/-- The rule with another sighash and other conditions on a record. -/
def passes (hash : Desc → Digest) (accepts : Key → Digest → Bytes ⊕ Record → Prop) (c : Check) (p : Bytes ⊕ Record) : Prop :=
  Describes c.d c.tx c.i ∧ c.arg.head? = some c.d.kind ∧ Presents c.tx c.arg p ∧ accepts c.K (hash c.d) p

def message (hash : Desc → Digest) (K : Key) : Request → Digest
  | .ordinary d => hash d
  | .record ds => listHash sha K (ds.map hash)

theorem proposed : passes (sighash sha) (Accepts sha verify) = Check.Passes sha verify ∧
    message sha (sighash sha) = fun K r => r.message sha K := ⟨rfl, by funext K r; cases r <;> rfl⟩

variable {sha verify} {sign : Key → Digest → Bytes}

theorem once_run (hash msg K ds i) (f : ∀ d ∈ ds, d.Fits) :
    (once hash K ds i).sim (signer msg) [] = .query (.inr (K, msg K (.record ds))) fun σ =>
      let ρ : Record := ⟨K, ds.map hash, σ.getD []⟩
      .pure ((⟨tx [ρ.bytes 0x11] [ρ.bytes 0x11], i, alice, desc 0x11 i, ρ.bytes 0x11⟩, .inr ρ),
        if σ.isSome then [(K, .record ds)] else []) := by
  have : ∀ d ∈ (Request.record ds).descs, d.Fits := f
  simp only [once, Comp.sim, signer, ite_eq_left this]; rfl

theorem pr_pure {α} (a : α) (E : α → Prop) [Decidable (E a)] : Pr (PMF.pure a) E = if E a then 1 else 0 := by
  rw [pr_eq_ex, ex_pure]; congr

theorem once_wins (short : ∀ K m, (sign K m).length < 2 ^ 16) (hash accepts K ds i) (f : ∀ d ∈ ds, d.Fits)
    (n : ds.length < 2 ^ 8) (new : K = alice → desc 0x11 i ∉ ds)
    (a : accepts alice (hash (desc 0x11 i)) (.inr ⟨K, ds.map hash, sign K (listHash sha K (ds.map hash))⟩)) :
    unauthorized (world sign) (message sha hash) (passes hash accepts) (once hash K ds i) = 1 := by
  classical
  rw [unauthorized, once_run _ _ _ _ _ f]
  simp only [world, PMF.pure_bind, Comp.run_query, Comp.run_pure, pr_pure]
  refine ite_eq_left ⟨trivial, ⟨describes (by simp [All]) i _ _, rfl, .inl (opens (by simpa) (short ..)), a⟩, fun r k => ?_⟩
  obtain ⟨e, rfl⟩ : alice = K ∧ r = .record ds := by simpa using k
  exact new e.symm

section
variable (short : ∀ K m, (sign K m).length < 2 ^ 16) (correct : ∀ K m, verify K m (sign K m))
include short correct

/-! Each weakened rule loses with probability 1, for every hash function and every signature scheme. -/

/-- The record's key is unchecked: a thief lists Alice's sighash in its own record. -/
theorem any_key : unauthorized (world sign) (message sha (sighash sha))
    (passes (sighash sha) fun K m p => Accepts sha verify (p.elim (fun _ => K) (·.key)) m p)
    (once (sighash sha) thief [desc 0x11 0] 0) = 1 :=
  once_wins short _ _ _ _ _ (by simpa using fits (by simp [All]) 0) (by simp) (fun e => absurd e (by decide))
    ⟨rfl, by simp, correct ..⟩

/-- The sighash need not be listed. -/
theorem unlisted : unauthorized (world sign) (message sha (sighash sha))
    (passes (sighash sha) fun K m p => p.elim (verify K m) fun ρ => ρ.key = K ∧ verify K (listHash sha K ρ.list) ρ.sig)
    (once (sighash sha) alice [] 0) = 1 :=
  once_wins short _ _ _ _ _ (by simp) (by simp) (by simp) ⟨rfl, correct ..⟩

/-- The flags are unsigned: a reference is replaced with a copy of the record. -/
theorem free_flags : let hash := fun d : Desc => sighash sha { d with kind := d.kind &&& 0xcf }
    unauthorized (world sign) (message sha hash) (passes hash (Accepts sha verify)) (once hash alice [desc 0x21 1] 1) = 1 :=
  once_wins short _ _ _ _ _ (by simpa using fits (by simp [All]) 1) (by simp)
    (fun _ e => absurd (desc_inj (List.mem_singleton.1 e)).1 (by decide)) ⟨rfl, List.mem_singleton.2 rfl, correct ..⟩

/-- The input is unsigned: the record also spends another input. -/
theorem whole_tx : let hash := fun d : Desc => sighash sha { d with ins := d.ins.map (fun l => (l.1, 0)) id }
    unauthorized (world sign) (message sha hash) (passes hash (Accepts sha verify)) (once hash alice [desc 0x11 0] 1) = 1 :=
  once_wins short _ _ _ _ _ (by simpa using fits (by simp [All]) 0) (by simp)
    (fun _ e => absurd (desc_inj (List.mem_singleton.1 e)).2 (by decide)) ⟨rfl, List.mem_singleton.2 rfl, correct ..⟩

/-- The collision term is needed: with a constant hash the rule loses, and the forger fails. -/
theorem collision_needed : let sha := fun _ => fill 32 0
    let A := once (sighash sha) alice [desc 0x11 0] 1
    unauthorized (world sign) (fun K r => r.message sha K) (Check.Passes sha verify) A = 1 ∧
      forgery verify (world sign) (forger sha A) = 0 := by
  classical
  intro sha A
  have f : ∀ d ∈ [desc 0x11 0], d.Fits := by simpa using fits (by simp [All]) 0
  refine ⟨?_, ?_⟩
  · rw [← (proposed sha verify).1, ← (proposed sha verify).2]
    exact once_wins short _ _ _ _ _ f (by simp)
      (fun _ e => absurd (desc_inj (List.mem_singleton.1 e)).2 (by decide)) ⟨rfl, List.mem_singleton.2 rfl, correct ..⟩
  · rw [forgery, forger, once_run _ _ _ _ _ f]
    simp [world, World.logged, Comp.bind, PMF.pure_map, exhibit, Request.message]
end

/-- A hash function that the kernel can evaluate. -/
def toy (x : Bytes) : Digest := ⟨le 32 ((num (x ++ [1]) % (2 ^ 255 - 19)) ^ 3 % (2 ^ 255 - 19)), le_length ..⟩

/-- The forgery term is needed: if every signature verifies, the rule loses without a request, and the finder fails. -/
theorem forgery_needed : let A : Attacker Empty fun _ => Unit := .pure (⟨tx [[1]] [], 0, alice, desc 1 0, [1]⟩, .inl [])
    unauthorized (world sign) (fun K r => r.message toy K) (Check.Passes toy fun _ _ _ => True) A = 1 ∧
      collides toy (world sign) (finder toy A) = 0 := by
  classical
  intro A
  have : collision toy ((desc 1 0).hashed toy) = none := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp only [unauthorized, A, world, PMF.pure_bind, Comp.sim_pure, Comp.run_pure, pr_pure]
    exact ite_eq_left ⟨trivial, ⟨describes (by simp [All]) 0 _ _, rfl, ⟨by decide, rfl⟩, trivial⟩, by simp⟩
  · simp [collides, finder, A, world, Comp.bind, checkHashed, this]

/-- A description that the key refused to sign does not count as supplied. -/
theorem refused_counts : let W : World Empty fun _ => Unit :=
      ⟨Unit, PMF.pure (), fun | .inr _, _ => PMF.pure (none, ()), fun _ K => K = alice⟩
    let A : Attacker Empty fun _ => Unit := .query (.inr (alice, .ordinary (desc 1 0))) fun _ =>
      .pure (⟨tx [[1]] [], 0, alice, desc 1 0, [1]⟩, .inl [])
    unauthorized W (fun K r => r.message sha K) (Check.Passes sha fun _ _ _ => True) A = 1 ∧
      forgery (fun _ _ _ => True) W (forger sha A) = 1 := by
  classical
  intro W A
  have f : ∀ d ∈ (Request.ordinary (desc 1 0)).descs, d.Fits := by simpa [Request.descs] using fits (by simp [All]) 0
  refine ⟨?_, ?_⟩
  · simp only [unauthorized, A, W, Comp.sim, signer, ite_eq_left f, Comp.bind, PMF.pure_bind, Comp.run_query, Comp.run_pure, pr_pure]
    exact ite_eq_left ⟨trivial, ⟨describes (by simp [All]) 0 _ _, rfl, ⟨by decide, rfl⟩, trivial⟩, by simp⟩
  · simp [forgery, forger, A, W, Comp.sim, signer, ite_eq_left f, Comp.bind, World.logged, PMF.pure_map]

/-- Both terms vanish for an attacker that shows the record that it requested, whose check passes. -/
theorem both_vanish (short : ∀ K m, (sign K m).length < 2 ^ 16) (correct : ∀ K m, verify K m (sign K m)) :
    let A := once (sighash toy) alice [desc 0x11 0] 0
    Pr ((world sign).start.bind ((A.sim (signer fun K r => r.message toy K) []).run (world sign).answer))
      (fun ((out, _), s) => (world sign).guarded s out.1.K ∧ out.1.Passes toy verify out.2) = 1 ∧
    forgery verify (world sign) (forger toy A) = 0 ∧ collides toy (world sign) (finder toy A) = 0 := by
  classical
  intro A
  have f : ∀ d ∈ [desc 0x11 0], d.Fits := by simpa using fits (by simp [All]) 0
  have : collision toy (tag "SharedSig" :: listInput toy alice [sighash toy (desc 0x11 0)] :: ((desc 0x11 0).hashed toy ++
      tag "SharedSig" :: listInput toy alice [sighash toy (desc 0x11 0)] :: (desc 0x11 0).hashed toy)) = none := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [once_run _ _ _ _ _ f]
    simp only [world, PMF.pure_bind, Comp.run_query, Comp.run_pure, pr_pure]
    exact ite_eq_left ⟨trivial, describes (by simp [All]) 0 _ _, rfl, .inl (opens (by simp) (short ..)), rfl, by simp, correct ..⟩
  · rw [forgery, forger, once_run _ _ _ _ _ f]
    simp [world, World.logged, Comp.bind, PMF.pure_map, exhibit, Request.message]
  · rw [collides, finder, once_run _ _ _ _ _ f]
    simp [world, Comp.bind, checkHashed, Request.hashed, this]

end Upgrade.Sharing.Witness
