import Refine.Graupel.Statement.Coordinator
/-! # The calls of src/hash.rs as step lemmas -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)

@[step] theorem hash_h_spec (x : Slice U8) : @hash.h C.X x ⦃ o => Are o.val (C.O (.H (bytes x.val))) ⦄ :=
  C.oracles.h x
@[step] theorem hash_matrix_spec (ρ : Str 32#usize) : @hash.matrix C.X ρ ⦃ m => IsMat m (C.O (.expandA (fixed 32 ρ.val))) ⦄ :=
  C.oracles.matrix ρ
@[step] theorem hash_commit_coin_spec (tid : _) (i : _) (r : _) (j : _) (o : _)
    (h0 : Names i j) (h1 : Are r.val o) :
    @hash.commit_coin C.X tid i r ⦃ d => dig d = (C.O (.coinCommit (dig tid) j o)).1 ⦄ :=
  C.oracles.commit_coin tid i r j o h0 h1
@[step] theorem hash_coin_piece_spec (tid : _) (i : _) (r : _) (j : _) (o : _)
    (h0 : Names i j) (h1 : Are r.val o) :
    @hash.coin_piece C.X tid i r ⦃ d => dig d = (C.O (.coinCommit (dig tid) j o)).2 ⦄ :=
  C.oracles.coin_piece tid i r j o h0 h1
@[step] theorem hash_coin_spec (tid : _) (s : _) (c : _) (y : _) (L : _) (pieces : _)
    (h0 : bytes s.val = numbers (support L)) (h1 : bytes c.val = row (entries L)) (h2 : bytes y.val = row pieces)
    (h3 : pieces.length ≤ 128) :
    @hash.coin C.X tid s c y ⦃ d => dig d = C.O (.coin (dig tid) L pieces) ⦄ :=
  C.oracles.coin tid s c y L pieces h0 h1 h2 h3
@[step] theorem hash_block_id_spec (c : _) (j : _) (b : Fin 8)
    (h0 : j.val = b.val) :
    @hash.block_id C.X c j ⦃ d => Are d.val (C.O (.blockId (dig c) b)) ⦄ :=
  C.oracles.block_id c j b h0
@[step] theorem hash_streams_spec (id : _)
     :
    @hash.streams C.X id 8#usize 8#usize 48#usize ⦃ v => nats v.val = vals (C.σ.symm (C.O (.streams (fixed 48 id.val)))) ⦄ :=
  C.oracles.streams id 
@[step] theorem hash_commit_w_spec (rid : _) (n : _) (i : _) (r : _) (a : Attempt) (j : _) (o : _)
    (h0 : n.val = a.val) (h1 : Names i j) (h2 : Are r.val o) :
    @hash.commit_w C.X rid n i r ⦃ y => dig y.1 = (C.O (.wCommit (dig rid) a j o)).1 ∧ nats y.2.val.val = vals (C.O (.wCommit (dig rid) a j o)).2 ⦄ :=
  C.oracles.commit_w rid n i r a j o h0 h1 h2
@[step] theorem hash_view_mask_spec (view : _) (i : _) (k : _) (n : _) (j : _) (κ : _) (a : Attempt)
    (h0 : Names i j) (h1 : Are k.val κ) (h2 : n.val = a.val) :
    @hash.view_mask C.X view i k n ⦃ m => Are m.val (C.O (.gate (dig view) j κ a)) ⦄ :=
  C.oracles.view_mask view i k n j κ a h0 h1 h2
@[step] theorem hash_lock_matrix_spec (rid : _) (n : _) (c : _) (k : _) (digit : _) (count : _) (a : Attempt) (ctilde : _) (tag : LockTag)
    (h0 : n.val = a.val) (h1 : Are c.val ctilde) (h2 : k.val = tag.elim 4 (·.1.val)) (h3 : digit.map (·.val) = tag.map (·.2.val)) (h4 : count.val ≤ 64 * 4 * 256) :
    @hash.lock_matrix C.X rid n c k digit count ⦃ v => (nats v.val.val).map (fun x : ℕ => (x : ℤ) - 384) = (matrixValues (C.O (.lockMatrix (dig rid) a ctilde tag))).take count.val ⦄ :=
  C.oracles.lock_matrix rid n c k digit count a ctilde tag h0 h1 h2 h3 h4
@[step] theorem hash_mask_z_spec (rid : _) (n : _) (i : _) (k : _) (m : _) (a : Attempt) (j : _) (uk : _)
    (h0 : n.val = a.val) (h1 : Names i j) (h2 : Are k.val uk) (h3 : m.val = 2 ^ 8 * q) :
    @hash.mask_z C.X rid n i k m ⦃ v => nats v.val.val = vals (C.O (.zMask (dig rid) a j uk)) ⦄ :=
  C.oracles.mask_z rid n i k m a j uk h0 h1 h2 h3
@[step] theorem hash_task_spec (x : _) (handle : _) (t : _)
    (h0 : bytes x.val = taskBytes handle t) :
    @hash.task C.X x ⦃ d => dig d = C.F.hash (.task handle t) ⦄ :=
  C.hashes.task x handle t h0
@[step] theorem hash_session_spec (tid : _) (s : _) (c : _) (coin : _) (L : _)
    (h0 : bytes s.val = numbers (support L)) (h1 : bytes c.val = row (entries L)) :
    @hash.session C.X tid s c coin ⦃ d => dig d = C.F.hash (.batch (dig tid) L (dig coin)) ⦄ :=
  C.hashes.session tid s c coin L h0 h1
@[step] theorem hash_batch_spec (sid : _) (l : Slice (Str 64#usize)) (h0 : l.length ≤ 8) :
    @hash.batch C.X sid l ⦃ d => dig d = C.F.hash (.blocks (dig sid) (l.val.map dig)) ⦄ :=
  C.hashes.batch sid l h0
@[step] theorem hash_view_bodies_spec (rid : _) (s : _) (y : _) (t : _) (x : _)
    (h0 : t.signers.Nonempty) (h1 : Shaped t x) (h2 : bytes s.val = numbers t.signers) (h3 : bytes y.val = bodiesBytes t x) :
    @hash.view_bodies C.X rid s y ⦃ d => dig d = C.F.hash (.bodies (dig rid) x) ⦄ :=
  C.hashes.view_bodies rid s y t x h0 h1 h2 h3
@[step] theorem hash_opening_view_spec (view : _) (l : _) (μ : _) (I : _)
    (h0 : bytes l.val = attemptBytes I) :
    @hash.opening_view C.X view l μ ⦃ d => dig d = C.F.hash (.request (dig view) I (bytes μ.val)) ⦄ :=
  C.hashes.opening_view view l μ I h0
@[step] theorem hash_view_openers_spec (view : _) (l : _) (s : _) (y : _) (I : Finset Attempt) (S : Finset Party) (x : _)
    (h0 : I.Nonempty) (h1 : S.Nonempty) (h2 : (∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a))) (h3 : bytes l.val = attemptBytes I) (h4 : bytes s.val = numbers S) (h5 : bytes y.val = byParty x) :
    @hash.view_openers C.X view l s y ⦃ d => dig d = C.F.hash (.openers (dig view) x) ⦄ :=
  C.hashes.view_openers view l s y I S x h0 h1 h2 h3 h4 h5
@[step] theorem hash_view_values_spec (view : _) (l : _) (y : _) (v : _)
    (h0 : bytes l.val = attemptBytes (support v)) (h1 : bytes y.val = valuesBytes v) :
    @hash.view_values C.X view l y ⦃ d => dig d = C.F.hash (.values (dig view) v) ⦄ :=
  C.hashes.view_values view l y v h0 h1
@[step] theorem hash_ciphertext_spec (x : _) (y : _) (ct : _)
    (h0 : bytes x.val = ringBytes ct.1) (h1 : bytes y.val = ringBytes ct.2) :
    @hash.ciphertext C.X x y ⦃ d => dig d = C.F.hash (.ciphertext ct) ⦄ :=
  C.hashes.ciphertext x y ct h0 h1
@[step] theorem hash_ciphertext_half_spec (x : _) (c : _) (h0 : bytes x.val = ringBytes c) :
    @hash.ciphertext_half C.X x ⦃ d => dig d = C.F.hash (.half c) ⦄ := C.hashes.half x c h0
@[step] theorem hash_lock_ciphertexts_spec (v : _) (l : Std.Array (Str 64#usize) 5#usize) (halves : Fin 5 → Digest)
    (h0 : l.val.map dig = List.ofFn halves) : @hash.lock_ciphertexts C.X v l ⦃ d => dig d = C.F.hash (.lock (dig v) halves) ⦄ :=
  C.hashes.lock v l halves h0
@[step] theorem hash_draw_spec (k : _) (i : _) (fresh : _) (word : _) (n : _) (view : _) (source : _) (length : _) (key : _) (j : _) (string : _) (u : _) (c : _)
    (h0 : Are k.val key) (h1 : Names i j) (h2 : Are fresh.val string) (h3 : bytes word.val = ascii (useName u)) (h4 : AtContext view n source c) (h5 : length.val ≤ (coinBytes u (C.F.prf key (.coins j string u c))).length) :
    @hash.draw C.X k i fresh word n view source length ⦃ v => bytes v.val.val = (coinBytes u (C.F.prf key (.coins j string u c))).take length.val ⦄ :=
  C.prfs.draw k i fresh word n view source length key j string u c h0 h1 h2 h3 h4 h5
@[step] theorem hash_pad_spec (k : _) (word : _) (low : _) (high : _) (view : _) (n : _) (source : _) (count : _) (modulus : _) (key : _) (i : _) (j : _) (m : _) (c : _)
    (h0 : Are k.val key) (h1 : bytes word.val = ascii (padName m)) (h2 : Names low i) (h3 : Names high j) (h4 : AtContext view n source c) (h5 : modulus.val = padModulus m) (h6 : count.val ≤ (padValues m (C.F.prf key (.pad i j m c))).length) :
    @hash.pad C.X k word low high view n source count modulus ⦃ v => nats v.val.val = (padValues m (C.F.prf key (.pad i j m c))).take count.val ⦄ :=
  C.prfs.pad k word low high view n source count modulus key i j m c h0 h1 h2 h3 h4 h5 h6
@[step] theorem hash_view_key_spec (k : _) (low : _) (high : _) (view : _) (target : _) (key : _) (i : _) (j : _) (l : _)
    (h0 : Are k.val key) (h1 : Names low i) (h2 : Names high j) (h3 : Names target l) :
    @hash.view_key C.X k low high view target ⦃ v => Are v.val (C.F.prf key (.gate i j (dig view) l)) ⦄ :=
  C.prfs.view_key k low high view target key i j l h0 h1 h2 h3
end Refine.Graupel
