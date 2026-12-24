import Witness.Sharing
import Proof.Malleability
/-! The conditions on malleability of Appendix F hold together, and each is needed. -/
namespace Upgrade.Sharing.Witness

/-- One elliptic-curve key, with two valid signatures of one byte on each message. -/
@[reducible] def curve : Curve := ⟨Unit, fun _ => 1, fun _ _ σ => σ = [7] ∨ σ = [8]⟩
def site (i k : ℕ) (ec : List Unit := []) : Site curve := ⟨i, .inl k, alice, ec, fill 4 255⟩
def issued (l : List (Request × Bytes)) : Issued curve := ⟨l.map fun x => (alice, x), fun _ _ σ => σ = [7]⟩

variable {sha : Bytes → Digest} {verify : Key → Digest → Bytes → Prop}
def record' (sha : Bytes → Digest) (ds : List Desc) (σ : Bytes) : Record := ⟨alice, ds.map (sighash sha), σ⟩

/-- A check passes on a record that was issued. -/
theorem passes_record {t : Tx} {i : Fin 2} {k κ ec a b ds σ arg sigs l} (ht : t = tx a b) (h : All κ)
    (v : verify alice (listHash sha alice (ds.map (sighash sha))) σ) (m : desc κ i ∈ ds) (hl : (.record ds, σ) ∈ l)
    (e : t.element i k = some (arg ++ List.flatten sigs)) (hd : arg.head? = some κ)
    (p : Presents t arg (.inr (record' sha ds σ))) (s : List.Forall₂ (fun _ σ => σ = [7]) ec sigs) :
    (site i k ec).Passes sha verify t ⟨desc κ i, arg, .inr (record' sha ds σ), sigs⟩ ∧
    (site i k ec).Genuine sha (issued l) ⟨desc κ i, arg, .inr (record' sha ds σ), sigs⟩ :=
  ⟨⟨e, rfl, ⟨ht ▸ describes h i a b, hd, p, rfl, List.mem_map_of_mem m, v⟩, s.imp fun _ _ e => ⟨by rw [e]; rfl, .inl e⟩⟩,
    ⟨_, List.mem_map_of_mem hl, rfl, rfl⟩, s⟩

/-- The elements of `tx a b` that begin with the type of a record are among the arguments. -/
theorem single {a b : List Bytes} {E} {sites : List (Site E)} {read}
    (h : ∀ e ∈ a.tail ++ b, ∀ k ∈ e.head?, flags k ≠ record) : Single sites (tx a b) read := by
  have tail : ∀ (a : List Bytes) (k : ℕ) e ρ r, (a ++ [[], [0xc2]])[k]? = some e → Opens e ρ r → a[k]? = some e := by
    intro a k e ρ r m o
    obtain ⟨κ, u, v⟩ := o.head
    rcases lt_or_ge k a.length with lt | le
    · rwa [List.getElem?_append_left lt] at m
    rw [List.getElem?_append_right le] at m
    have := List.mem_of_getElem? m
    simp at this
    rcases this with rfl | rfl <;> simp at u
    exact absurd (u ▸ v) (by decide)
  have : ∀ i k e ρ r, (tx a b).element i k = some e → Opens e ρ r → i = 0 ∧ k = 0 := by
    intro i k e ρ r m o
    obtain ⟨κ, u, v⟩ := o.head
    match i, k with
    | 0, 0 => exact ⟨rfl, rfl⟩
    | 0, k + 1 =>
      have := tail a _ _ _ _ m o
      exact (h e (List.mem_append_left _ (List.mem_of_getElem? (List.getElem?_tail.trans this))) κ u v).elim
    | 1, k => exact (h e (List.mem_append_right _ (List.mem_of_getElem? (tail b _ _ _ _ m o))) κ u v).elim
    | i + 2, k => simp [Tx.element, tx] at m
  intro _ _ ρ _ i k i' k' r r' e m e' m' o o'
  have h₁ := this _ _ _ _ _ m o; have h₂ := this _ _ _ _ _ m' o'; omega

theorem separated {sites : List (Site curve)} {t read I} (h : ∀ s ∈ sites, ∀ s' ∈ sites, s'.i = s.i → s' = s) :
    Separated sha sites t read I := fun s m => .inl fun s' m' e _ _ => h s m s' m' e

theorem fits₁ (i) : (desc 0x11 i).Fits := fits (by simp [All]) i
theorem fits₂ (i) : (desc 0x21 i).Fits := fits (by simp [All]) i

theorem once_of_one (x) : Once (issued [x]) := ⟨by simp [issued], by simp +contextual [issued]⟩

/-- Condition 1 lets two keys sign the same description. -/
theorem once_per_key {K K' : Key} (ne : K ≠ K') (x y) : Once (E := curve) ⟨[(K, x), (K', y)], fun _ _ _ => False⟩ :=
  ⟨by simp [ne, ne.symm], nofun⟩

theorem variant {sites : List (Site curve)} {a a' b b' : List Bytes}
    (h : ∀ k : ℕ, (a' ++ [[], [0xc2]])[k]? = (a ++ [[], [0xc2]])[k]? ∨ ∃ s ∈ sites, s.i = 0 ∧ s.k = .inl k)
    (h' : ∀ k : ℕ, (b' ++ [[], [0xc2]])[k]? = (b ++ [[], [0xc2]])[k]? ∨ ∃ s ∈ sites, s.i = 1 ∧ s.k = .inl k) :
    Variant sites (tx a b) (tx a' b') := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [tx, parts], fun i k => ?_⟩
  match i with
  | 0 => exact h k
  | 1 => exact h' k
  | i + 2 => exact .inl rfl

/-- The backup leaf of Appendix C, `<salt> OP_DROP <key> OP_CHECKSIG`. -/
def leaf (salt : Fixed 16) (K : Key) : Str := ⟨0x10 :: salt.1 ++ [0x75, 49, 1] ++ K.1 ++ [0xac], by simp [salt.2, K.2]⟩

/-- The push of the salt is the type of a record, and under some keys the whole leaf reads as one. -/
theorem leaf_opens (salt : Fixed 16) : ∃ ρ rest, Opens (leaf salt alice).1 ρ rest :=
  ⟨⟨⟨salt.1 ++ [0x75, 49, 1] ++ List.replicate 29 0, by simp [salt.2]⟩, [], []⟩, List.replicate 16 0 ++ [0xac],
    by simp, by simp, 0x10, by unfold Allowed; decide, by decide, by simp [leaf, alice, fill, Record.bytes, le]⟩

/-- Two coins at one address, spent through that leaf with a record and a reference, meet all the conditions, whatever the
salt and the key. -/
theorem one_address (salt : Fixed 16) (K : Key) {sign : Digest → Bytes} (l : ∀ m, (sign m).length < 2 ^ 16)
    (v : ∀ m, verify K m (sign m)) : ∃ (sites : List (Site curve)) (t : Tx) (read : _) (I : _),
    sites.map (fun s => (s.i, s.K)) = [(0, K), (1, K)] ∧ (∀ i < 2, t.element i 1 = some (leaf salt K).1) ∧
    Signed sha verify sites t read I ∧ Once I ∧ Used sites t read I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let d (κ : UInt8) (i : Fin 2) : Desc := { desc κ i with script := leaf salt K }
  let ds := [d 0x11 0, d 0x21 1]
  let σ := sign (listHash sha K (ds.map (sighash sha)))
  let ρ : Record := ⟨K, ds.map (sighash sha), σ⟩
  have o : Opens (ρ.bytes 0x11) ρ [] := opens (by simp [ρ, ds]) (l _)
  let t : Tx := ⟨fill 4 2, fill 4 0,
    [⟨coin 0, [ρ.bytes 0x11, (leaf salt K).1, [0xc2]]⟩, ⟨coin 1, [ref 0, (leaf salt K).1, [0xc2]]⟩], [pay]⟩
  have D₀ : Describes (d 0x11 0) t 0 := ⟨fits₁ 0, rfl, rfl, by simp [t, d, desc, parts]; decide⟩
  have D₁ : Describes (d 0x21 1) t 1 := ⟨fits₂ 1, rfl, rfl, by simp [t, d, desc, parts]; decide⟩
  refine ⟨[⟨0, .inl 0, K, [], fill 4 255⟩, ⟨1, .inl 0, K, [], fill 4 255⟩], t, fun s => if s.i = 0 then
    ⟨d 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨d 0x21 1, ref 0, .inr ρ, []⟩, ⟨[(K, .record ds, σ)], fun _ _ σ => σ = [7]⟩,
    rfl, by rintro (_ | _ | i) h <;> first | rfl | omega, ⟨by simp [t, coin, fill], ?_, ?_⟩,
    ⟨by simp, by simp +contextual⟩, by simp [Used, Request.descs, ds], ?_, separated (by simp)⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨⟨by simp [t, Tx.element, Site.argument], rfl, ⟨D₀, rfl, .inl o, rfl, by simp [ρ, ds, Site.check], v _⟩, .nil⟩, ⟨_, .head _, rfl, rfl⟩, .nil⟩,
      ⟨⟨rfl, rfl, ⟨D₁, rfl, refers rfl o, rfl, by simp [ρ, ds, Site.check], v _⟩, .nil⟩, ⟨_, .head _, rfl, rfl⟩, .nil⟩, by simp⟩
  · simpa [Request.descs, ds] using ⟨fits₁ 0, fits₂ 1⟩
  · have first : ∀ i k e r, t.element i k = some e → Opens e ρ r → i = 0 ∧ k = 0 := by
      rintro i k e r m ⟨-, -, κ, -, -, rfl⟩
      have long : 116 ≤ (ρ.bytes κ ++ r).length := by
        simp [Record.bytes, ρ, ds, le, K.2, (sighash sha _).2]; omega
      have short : (leaf salt K).1.length = 69 := by simp [leaf, salt.2, K.2]
      generalize ρ.bytes κ ++ r = e at m long
      rcases i with _ | _ | i <;> rcases k with _ | _ | _ | k <;> simp [t, Tx.element] at m ⊢ <;> subst m <;>
        first | omega | simp [ref] at long
    intro s _ ρ' p i k i' k' r r' e m e' m' a a'
    obtain rfl : ρ = ρ' := by dsimp only at p; split_ifs at p <;> exact Sum.inr.inj p
    have h₁ := first _ _ _ _ m a; have h₂ := first _ _ _ _ m' a'; omega

/-- Three elliptic-curve keys. -/
@[reducible] def three : Curve := ⟨Fin 3, fun _ => 1, fun _ _ σ => σ = [7]⟩

/-- Two hybrids on one SHRINCS key, checked by one script with no separator as in Chapter 1, meet all the conditions, with
ordinary signatures (`κ = κ' = 1`) and with a record and a reference. -/
theorem shared_key {sign : Digest → Bytes} (l : ∀ m, (sign m).length < 2 ^ 16) (v : ∀ m, verify alice m (sign m))
    {κ κ' : UInt8} (h : κ = 0x01 ∧ κ' = 0x01 ∨ κ = 0x11 ∧ κ' = 0x21) : ∃ (t : Tx) (read : _) (I : _),
    let sites : List (Site three) := [⟨0, .inl 0, alice, [0], fill 4 255⟩, ⟨0, .inl 1, alice, [1], fill 4 255⟩]
    sites.map (fun s => (read s).d.kind) = [κ, κ'] ∧
    Signed sha verify sites t read I ∧ Once I ∧ Used sites t read I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let ec (k : Fin 3) (m : Digest) (σ : Bytes) := k ≠ 2 ∧ σ = [7] ∧ m = sighash sha (desc (if k = 0 then κ else κ') 0)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let σ := sign (sighash sha (desc 1 0))
    have D := describes (k := 1) (by simp [All]) 0 [1 :: σ ++ [7], 1 :: σ ++ [7]] []
    refine ⟨tx [1 :: σ ++ [7], 1 :: σ ++ [7]] [], fun _ => ⟨desc 1 0, 1 :: σ, .inl σ, [[7]]⟩,
      ⟨[(alice, .ordinary (desc 1 0), σ)], ec⟩, rfl, ⟨by simp [tx, coin, fill], ?_, by simpa [Request.descs] using D.1⟩,
      ⟨by simp, by simp +contextual [ec]⟩, by simp [Used, Request.descs], fun _ _ _ p => (nomatch p), ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨⟨⟨rfl, rfl, ⟨D, rfl, ⟨by decide, rfl⟩, v _⟩, by simp⟩, ⟨_, .head _, rfl, rfl⟩, by simp [ec]⟩,
        ⟨⟨rfl, rfl, ⟨D, rfl, ⟨by decide, rfl⟩, v _⟩, by simp⟩, ⟨_, .head _, rfl, rfl⟩, by simp [ec]⟩, by simp⟩
    · simp +contextual [Separated, ec]
  · let ds := [desc 0x11 0, desc 0x21 0]
    let σ := sign (listHash sha alice (ds.map (sighash sha)))
    let ρ := record' sha ds σ
    have o : ∀ r, Opens (ρ.bytes 0x11 ++ r) ρ r := fun r =>
      ⟨by simp [ρ, record', ds], l _, 0x11, by unfold Allowed; decide, by decide, rfl⟩
    have D := fun κ h => describes (k := κ) h 0 [ρ.bytes 0x11 ++ [7], ref 0 ++ [7]] []
    refine ⟨tx [ρ.bytes 0x11 ++ [7], ref 0 ++ [7]] [], fun s => if s.k = .inl 0 then ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, [[7]]⟩
      else ⟨desc 0x21 0, ref 0, .inr ρ, [[7]]⟩, ⟨[(alice, .record ds, σ)], ec⟩, rfl,
      ⟨by simp [tx, coin, fill], ?_, by simp [Request.descs, ds, fits₁, fits₂]⟩,
      ⟨by simp, by simp +contextual [ec]⟩, by simp [Used, Request.descs, ds], single (by simp [ref]; decide), ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨⟨⟨rfl, rfl, ⟨D _ (by simp [All]), rfl, .inl (opens (o []).1 (l _)), rfl, by simp [ρ, record', ds, Site.check], v _⟩,
          by simp⟩, ⟨_, .head _, rfl, rfl⟩, by simp [ec]⟩,
        ⟨⟨rfl, rfl, ⟨D _ (by simp [All]), rfl, refers rfl (o [7]), rfl, by simp [ρ, record', ds, Site.check], v _⟩,
          by simp⟩, ⟨_, .head _, rfl, rfl⟩, by simp [ec]⟩, by simp⟩
    · simp +contextual [Separated, ec]

variable {sign : Digest → Bytes} (l : ∀ m, (sign m).length < 2 ^ 16) (v : ∀ m, verify alice m (sign m))
include l v

/-- A record and a reference, both under a hybrid key, meet all the conditions. -/
theorem conditions_met : ∃ (sites : List (Site curve)) (t : Tx) (read : _) (I : _), sites.length = 2 ∧
    Signed sha verify sites t read I ∧ Once I ∧ Used sites t read I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let ds := [desc 0x11 0, desc 0x21 1]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  replace l : σ.length < 2 ^ 16 := l _
  let ρ := record' sha ds σ
  have o : Opens (ρ.bytes 0x11 ++ [7]) ρ [7] := ⟨by simp [ρ, record', ds], l, 0x11, by unfold Allowed; decide, by decide, rfl⟩
  refine ⟨[site 0 0 [()], site 1 0 [()]], tx [ρ.bytes 0x11 ++ [7]] [ref 0 ++ [7]], fun s => if s.i = 0 then
    ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, [[7]]⟩ else ⟨desc 0x21 1, ref 0, .inr ρ, [[7]]⟩, issued [(.record ds, σ)], rfl,
    ⟨by simp [tx, coin, fill], ?_, ?_⟩, once_of_one _, ?_, single (by simp [ref]; decide), separated (by simp [site])⟩
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (.inl (opens o.1 l)) (by simp),
      passes_record (i := 1) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (refers rfl o) (by simp), by simp⟩
  · simp [issued, Request.descs, ds, fits₁, fits₂]
  · simp [Used, issued, Request.descs, ds, site]

/-- A record, and a script that pushes its own reference to it and takes no argument, meet all the conditions. -/
theorem pushed_reference : ∃ (t : Tx) (read : _) (I : _),
    let sites : List (Site curve) := [site 0 0, ⟨1, .inr (ref 0), alice, [], fill 4 255⟩]
    (t.ins.map (·.witness))[1]? = some [5 :: ref 0 ++ [49, 1] ++ alice.1 ++ [0xac], [0xc2]] ∧
    Signed sha verify sites t read I ∧ Once I ∧ Used sites t read I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let s : Str := ⟨5 :: ref 0 ++ [49, 1] ++ alice.1 ++ [0xac], by simp [ref, alice.2]⟩
  let d : Desc := { desc 0x21 1 with script := s }
  let ds := [desc 0x11 0, d]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  let ρ := record' sha ds σ
  have o : Opens (ρ.bytes 0x11) ρ [] := opens (by simp [ρ, record', ds]) (l _)
  let t : Tx := ⟨fill 4 2, fill 4 0, [⟨coin 0, [ρ.bytes 0x11, [], [0xc2]]⟩, ⟨coin 1, [s.1, [0xc2]]⟩], [pay]⟩
  have D₀ : Describes (desc 0x11 0) t 0 := ⟨fits₁ 0, rfl, rfl, by simp [t, desc, parts]; decide⟩
  have D₁ : Describes d t 1 := ⟨fits₂ 1, rfl, rfl, by simp [t, d, desc, parts]; decide⟩
  refine ⟨t, fun s => if s.i = 0 then ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨d, ref 0, .inr ρ, []⟩,
    issued [(.record ds, σ)], rfl, ⟨by simp [t, coin, fill], ?_, ?_⟩, once_of_one _,
    by simp [Used, issued, Request.descs, ds, site], ?_, separated (by simp [site])⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨⟨by simp [t, Tx.element, Site.argument, site], rfl,
        ⟨D₀, rfl, .inl o, rfl, by simp [ρ, record', ds, Site.check, site], v _⟩, .nil⟩, ⟨_, .head _, rfl, rfl⟩, .nil⟩,
      ⟨⟨rfl, rfl, ⟨D₁, rfl, refers rfl o, rfl, by simp [ρ, record', ds, Site.check], v _⟩, .nil⟩, ⟨_, .head _, rfl, rfl⟩, .nil⟩,
      by simp⟩
  · simpa [issued, Request.descs, ds] using ⟨fits₁ 0, fits₂ 1⟩
  · have first : ∀ i k e r, t.element i k = some e → Opens e ρ r → i = 0 ∧ k = 0 := by
      intro i k e r m a
      obtain ⟨κ, u, f⟩ := a.head
      rcases i with _ | _ | i <;> rcases k with _ | _ | _ | k <;> simp [t, Tx.element] at m ⊢ <;> subst m <;>
        simp [s] at u <;> exact absurd (u ▸ f) (by decide)
    intro s _ ρ' p i k i' k' r r' e m e' m' a a'
    obtain rfl : ρ = ρ' := by dsimp only at p; split_ifs at p <;> exact Sum.inr.inj p
    have h₁ := first _ _ _ _ m a; have h₂ := first _ _ _ _ m' a'; omega

/-- Other witnesses pass the same checks with signatures that were all issued, and no hashed strings collide. -/
def Malleable (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop)
    (c : List (Site curve) → Tx → (Site curve → Reading) → Issued curve → Prop) : Prop :=
  ∃ (sites : _) (t t' : Tx) (read read' : Site curve → Reading) (I : _), Signed sha verify sites t read I ∧ c sites t read I ∧ Variant sites t t' ∧
    (∀ s ∈ sites, s.Passes sha verify t' (read' s) ∧ s.Genuine sha I (read' s)) ∧ t' ≠ t ∧
    collision sha (allHashed sha sites read read' I) = none

/-- The requests that the examples below make. -/
def requests : List Request := [.record [desc 0x11 0, desc 0x21 1, desc 0x11 1], .record [desc 0x11 0, desc 0x21 1],
  .record [desc 0x11 0, desc 0x21 0], .record [desc 0x11 0], .ordinary (desc 1 0)]

/-- The strings hashed for any one of them do not collide. -/
def Apart (sha : Bytes → Digest) : Prop := ∀ r ∈ requests, collision sha (r.hashed sha alice) = none

omit l v in
theorem toy_apart : Apart toy := by unfold Apart; decide +kernel

omit l v in
theorem clear (c : Apart sha) (r) (m : r ∈ requests) {L} (s : L ⊆ r.hashed sha alice) : collision sha L = none :=
  List.find?_eq_none.2 fun (_, _) a => List.find?_eq_none.1 (c r m) _
    (List.pair_mem_product.2 ((List.pair_mem_product.1 a).imp (s ·) (s ·)))

variable (c : Apart sha)
include c

/-- An unused sighash lets a relay replace a reference with the record. -/
theorem unused_sighash : Malleable sha verify fun sites t read I => Once I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let ds := [desc 0x11 0, desc 0x21 1, desc 0x11 1]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  replace l : σ.length < 2 ^ 16 := l _
  let ρ := record' sha ds σ
  have o : Opens (ρ.bytes 0x11) ρ [] := opens (by simp [ρ, record', ds]) l
  refine ⟨[site 0 0, site 1 0], tx [ρ.bytes 0x11] [ref 0], tx [ρ.bytes 0x11] [ρ.bytes 0x11], fun s => if s.i = 0 then
    ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨desc 0x21 1, ref 0, .inr ρ, []⟩, fun s => if s.i = 0 then
    ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨desc 0x11 1, ρ.bytes 0x11, .inr ρ, []⟩, issued [(.record ds, σ)],
    ⟨by simp [tx, coin, fill], ?_, ?_⟩, ⟨once_of_one _, single (by simp [ref]; decide), separated (by simp [site])⟩,
    variant (by simp) ?_, ?_, by simp [tx, ref, Record.bytes], clear c (.record ds) (by simp [requests, ds]) (by
      simp +contextual [allHashed, checkHashed, Request.hashed, issued, site, record', ds, ρ, List.subset_def, or_imp])⟩
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element, ρ]) rfl (.inl o) .nil,
      passes_record (i := 1) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (refers rfl o) .nil, by simp⟩
  · simp [issued, Request.descs, ds, fits₁, fits₂]
  · rintro (_ | k) <;> simp [site]
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element, ρ]) rfl (.inl o) .nil,
      passes_record (i := 1) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element, ρ]) rfl (.inl o) .nil,
      by simp⟩

/-- A second copy of a record lets a relay repoint a reference. -/
theorem second_copy : Malleable sha verify fun sites t read I => Once I ∧ Used sites t read I ∧ Separated sha sites t read I := by
  let ds := [desc 0x11 0, desc 0x21 1]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  replace l : σ.length < 2 ^ 16 := l _
  let ρ := record' sha ds σ
  have o : Opens (ρ.bytes 0x11) ρ [] := opens (by simp [ρ, record', ds]) l
  refine ⟨[site 0 0, site 1 0], tx [ρ.bytes 0x11, ρ.bytes 0x11] [ref 0], tx [ρ.bytes 0x11, ρ.bytes 0x11] [ref 1],
    fun s => if s.i = 0 then ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨desc 0x21 1, ref 0, .inr ρ, []⟩,
    fun s => if s.i = 0 then ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, []⟩ else ⟨desc 0x21 1, ref 1, .inr ρ, []⟩,
    issued [(.record ds, σ)], ⟨by simp [tx, coin, fill], ?_, ?_⟩, ⟨once_of_one _, ?_, separated (by simp [site])⟩,
    variant (by simp) ?_, ?_, by simp [tx, ref], clear c (.record ds) (by simp [requests, ds]) (by
      simp +contextual [allHashed, checkHashed, Request.hashed, issued, site, record', ds, ρ, List.subset_def, or_imp])⟩
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element, ρ]) rfl (.inl o) .nil,
      passes_record (i := 1) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (refers rfl o) .nil, by simp⟩
  · simp [issued, Request.descs, ds, fits₁, fits₂]
  · simp [Used, issued, Request.descs, ds, site]
  · rintro (_ | k) <;> simp [site]
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element, ρ]) rfl (.inl o) .nil,
      passes_record (i := 1) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (refers rfl o) .nil, by simp⟩

/-- A key that one script checks twice lets a relay replace a reference with the record, also under hybrids whose `n`
elliptic-curve parts have signed both sighashes. -/
theorem repeated_key (n : ℕ) : Malleable sha verify fun sites t read I =>
    (∀ s ∈ sites, s.ec.length = n) ∧ Once I ∧ Used sites t read I ∧ Single sites t read := by
  let ds := [desc 0x11 0, desc 0x21 0]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  replace l : σ.length < 2 ^ 16 := l _
  let ρ := record' sha ds σ
  let ec := List.replicate n ()
  let x : List Bytes := List.replicate n [7]
  have s : List.Forall₂ (fun _ σ => σ = [7]) ec x := by simp +contextual [ec, x, List.forall₂_iff_get]
  have o : Opens (ρ.bytes 0x11) ρ [] := opens (by simp [ρ, record', ds]) l
  have o' : Opens (ρ.bytes 0x11 ++ x.flatten) ρ x.flatten := ⟨o.1, l, 0x11, by unfold Allowed; decide, by decide, rfl⟩
  refine ⟨[site 0 0 ec, site 0 1 ec], tx [ρ.bytes 0x11 ++ x.flatten, ref 0 ++ x.flatten] [],
    tx [ρ.bytes 0x11 ++ x.flatten, ρ.bytes 0x11 ++ x.flatten] [],
    fun s => if s.k = .inl 0 then ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, x⟩ else ⟨desc 0x21 0, ref 0, .inr ρ, x⟩,
    fun s => ⟨desc 0x11 0, ρ.bytes 0x11, .inr ρ, x⟩, issued [(.record ds, σ)], ⟨by simp [tx, coin, fill], ?_, ?_⟩,
    ⟨by simp [site, ec], once_of_one _, ?_, single (by simp [ref]; decide)⟩,
    variant ?_ (by simp), ?_, by simp [tx, ref, Record.bytes], clear c (.record ds) (by simp [requests, ds]) (by
      simp +contextual [allHashed, checkHashed, Request.hashed, issued, site, record', ds, ρ, List.subset_def, or_imp])⟩
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (.inl o) s,
      passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (refers rfl o') s, by simp⟩
  · simp [issued, Request.descs, ds, fits₁, fits₂]
  · simp [Used, issued, Request.descs, ds, site]
  · rintro (_ | _ | k) <;> simp [site]
  · simp only [List.forall_mem_cons]
    exact ⟨passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (.inl o) s,
      passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) rfl rfl (.inl o) s, by simp⟩

/-- A SHRINCS key that signs the same list twice lets a relay exchange the signatures. -/
theorem signed_twice {sign' : Digest → Bytes} (v' : ∀ m, verify alice m (sign' m)) (ne : ∀ m, sign' m ≠ sign m)
    (len : ∀ m, (sign' m).length = (sign m).length) :
    Malleable sha verify fun sites t read I =>
      Once ⟨[], I.ec⟩ ∧ Used sites t read I ∧ Single sites t read ∧ Separated sha sites t read I := by
  let ds := [desc 0x11 0]
  let σ := sign (listHash sha alice (ds.map (sighash sha)))
  let σ' := sign' (listHash sha alice (ds.map (sighash sha)))
  replace l : σ.length < 2 ^ 16 := l _
  replace len : σ'.length = σ.length := len _
  replace ne : σ' ≠ σ := ne _
  have o : ∀ σ, σ.length < 2 ^ 16 → Opens ((record' sha ds σ).bytes 0x11) (record' sha ds σ) [] :=
    fun σ l => opens (by simp [record', ds]) l
  refine ⟨[site 0 0], tx [(record' sha ds σ).bytes 0x11] [], tx [(record' sha ds σ').bytes 0x11] [],
    fun _ => ⟨desc 0x11 0, (record' sha ds σ).bytes 0x11, .inr (record' sha ds σ), []⟩,
    fun _ => ⟨desc 0x11 0, (record' sha ds σ').bytes 0x11, .inr (record' sha ds σ'), []⟩,
    issued [(.record ds, σ), (.record ds, σ')], ⟨by simp [tx, coin, fill], ?_, ?_⟩,
    ⟨⟨by simp, by simp +contextual [issued]⟩, ?_, single (by simp), separated (by simp)⟩, variant ?_ (by simp), ?_,
    by simp [tx, Record.bytes, record', ne, len], clear c (.record ds) (by simp [requests, ds]) (by
      simp +contextual [allHashed, checkHashed, Request.hashed, issued, site, record', ds, List.subset_def, or_imp])⟩
  · simp only [List.forall_mem_singleton]
    exact passes_record (i := 0) rfl (by simp [All]) (v _) (by simp [ds]) (by simp) (by simp [tx, Tx.element]) rfl
      (.inl (o σ l)) .nil
  · simp [issued, Request.descs, ds, fits₁]
  · simp [Used, issued, Request.descs, ds, site]
  · rintro (_ | k) <;> simp [site]
  · simp only [List.forall_mem_singleton]
    exact passes_record (i := 0) rfl (by simp [All]) (v' _) (by simp [ds]) (by simp) (by simp [tx, Tx.element]) rfl
      (.inl (o σ' (len ▸ l))) .nil

omit l in
/-- So does the elliptic-curve part of a hybrid that signs the same sighash twice. -/
theorem curve_signed_twice : Malleable sha verify fun sites t read I =>
    Once (E := curve) ⟨I.shrincs, fun _ _ _ => False⟩ ∧ Used sites t read I ∧ Single sites t read ∧
      Separated sha sites t read I := by
  let σ := sign (sighash sha (desc 1 0))
  let I : Issued curve := ⟨[(alice, .ordinary (desc 1 0), σ)], curve.verify⟩
  have p : ∀ x : UInt8, x = 7 ∨ x = 8 →
      (site 0 0 [()]).Passes sha verify (tx [1 :: σ ++ [x]] []) ⟨desc 1 0, 1 :: σ, .inl σ, [[x]]⟩ ∧
      (site 0 0 [()]).Genuine sha I ⟨desc 1 0, 1 :: σ, .inl σ, [[x]]⟩ := fun x h =>
    ⟨⟨rfl, rfl, ⟨describes (by simp [All]) 0 _ _, rfl, ⟨by decide, rfl⟩, v _⟩, .cons ⟨rfl, by simpa using h⟩ .nil⟩,
      ⟨_, .head _, rfl, rfl⟩, .cons (by simpa [I] using h) .nil⟩
  refine ⟨[site 0 0 [()]], tx [1 :: σ ++ [7]] [], tx [1 :: σ ++ [8]] [], fun _ => ⟨desc 1 0, 1 :: σ, .inl σ, [[7]]⟩,
    fun _ => ⟨desc 1 0, 1 :: σ, .inl σ, [[8]]⟩, I, ⟨by simp [tx, coin, fill], by simpa using p 7 (.inl rfl), ?_⟩,
    ⟨⟨by simp [I], by simp⟩, by simp [Used, I, Request.descs, site], single (by simp), separated (by simp)⟩,
    variant ?_ (by simp), by simpa using p 8 (.inr rfl), by simp [tx],
    clear c (.ordinary (desc 1 0)) (by simp [requests]) (by simp [allHashed, checkHashed, Request.hashed, I])⟩
  · simpa [I, Request.descs] using fits (by simp [All]) 0
  · rintro (_ | k) <;> simp [site]

end Upgrade.Sharing.Witness
