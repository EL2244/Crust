import StagedHelpers.Statement.Identity
/-! # Staged openings on three helpers: names, streams, pieces and messages

Three *helpers* hold the key in three pieces, and each batch gives them the roles of dealer and of two *evaluators* (`Nunatak/Statement/Protocol`,
where the evaluators are called signers). Each outside signer has one seed with the two holders of each piece. This file defines what a seed gives
in a batch, the oracles, the pieces of nonces and attempts, the rows of the hand-off and the messages of a signer, all as functions of values. It follows
section 3 of proofs/stored-value.md, on sections 2 to 4 of proofs/nunatak-helpers.md. The form `seeds` is defined in this folder alone. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (Party Role Roles ModPair lackedBy xi xi')

/-- The field of the locks, the packing of `(ψ, ψ')` into 256 elements, and the scalars by which a challenge acts on them. -/
structure Lock where
  (F : Type) [field : Field F] [fin : Fintype F] [alg : Algebra Fq F]
  (pack : ModPair →ₗ[Fq] (Fin 256 → F)) (slot : Chal → Fin 256 → Fq)
attribute [instance] Lock.field Lock.fin Lock.alg
/-- Section 2 of proofs/nunatak-helpers.md takes the field with `q^11` elements and the slots of the NTT, which meet this at `ε = q^-11` (`Witness.designLock_ok`). -/
structure Lock.Ok (L : Lock) (ε : ℝ) : Prop where
  inj : Injective L.pack
  acts : ∀ c (v : ModPair) n, L.pack (scale c v.1, scale c v.2) n = L.slot c n • L.pack v n
  large : 1 / (Fintype.card L.F : ℝ) ≤ ε ∧ 1 / 2 ^ 256 ≤ ε

/-! ## Names -/
/-- The number of a nonce or of an attempt in its batch. -/
abbrev Ix := Fin 64
/-- An attempt, or a nonce: the name of the batch that holds it or made it, and its number. -/
abbrev Item := ℕ × Ix
/-- Subkeys and MACs have 32 bytes. -/
abbrev Word := Fin 32 → Fin 256
/-- A rounding `g`. -/
abbrev Top := Vec 5 (ZMod 8)
/-- The forms: the stored value late, no stored value, three seeds late, and early. -/
inductive Form | late | bare | seeds | early
/-- What all batches on one stock of nonces share. A signer is named by the number of its registration. -/
structure Pool where (form : Form) (roles : Roles) (signers : Finset ℕ)
/-- The count of new nonces, and for each attempt its nonce: a new one (`none`), or one of a named batch. -/
structure Plan where (fresh : ℕ) (attempts : List (Option ℕ × Ix))
/-- A request, with the fresh values of the signers and of the two evaluators. -/
structure Request where (pool : Pool) (plan : Plan) (salt : ℕ → ℕ) (fresh : Fin 2 → ℕ)
/-- The named nonces of a plan. -/
def Plan.old (p : Plan) : List Item := p.attempts.filterMap fun x => x.1.map (·, x.2)
/-- The nonce of attempt `t` of the batch `b`. -/
def Plan.nonce (p : Plan) (b : ℕ) (t : Ix) : Item := let x := p.attempts.getD t (none, 0); (x.1.getD b, x.2)

variable (L : Lock)
/-- A vector `x` or a key `K`, of 259 elements. -/
abbrev Long := (Fin 256 → L.F) × (Piece → L.F)
/-- The streams of one seed in one batch. `sigma` and `tau` are listed by lock and holder. A form leaves some fields unread. -/
structure Streams where
  (xi : Ix → Vec 5 Fq) (ru rm reta rv : Ix → L.F) (low : Ix → Vec 6 Fq) (sub : Ix → Word) (tau : Piece → Role → Ix → L.F)
  (s : Vec 5 Fq) (key : Long L) (view : L.F × L.F) (sigma : Piece → Role → Fin 256 → L.F)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype (Streams L) := Fintype.ofEquiv _ (proxy_equiv% Streams L)
instance : Inhabited (Streams L) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- What a pair key gives in one batch: `m'` and `u'` of each attempt. -/
abbrev Short := Ix → Vec 6 (Fin 18) × Vec 6 (Fin 16)

/-! ## Oracles -/
/-- The oracle `G` in its five uses, and the hash of a view. -/
inductive Hash
  | eta (α : Item) (K : Piece) (R : L.F) | mask (α : Item) (K : Piece) (R : L.F) | digit (ν : Item) (K : Piece) (R : L.F)
  | pad (α : Item) (K : Piece) (R : L.F) | sub (α : Item) (K : Piece) (j : ℕ) (k : Word)
  | view (α : Item) (msg : Bytes) (R : Piece → L.F) (v : ModPair)
/-- What a MAC covers: the verdict of evaluator `e` for signer `j` on a batch and its list, or the token of a helper on a nonce and its rounding. -/
inductive Mac | verdict (b : ℕ) (e : Fin 2) (j : ℕ) (list : Ix → High) | token (h : Party) (ν : Item) (g : Top)
/-- All random functions. `hidden b S` holds the streams of the signers `S` and the values of the pair key, for the piece that the corrupt helper lacks. -/
inductive Table | hash (z : Hash L) | mac (z : Mac) | hidden (b : ℕ) (S : Finset ℕ)
variable {L}
abbrev Hash.Val : Hash L → Type
  | eta .. => High | mask .. => Vec 5 (Fin 342) | digit .. => Top | pad .. | sub .. => Vec 6 Fq | view .. => L.F × L.F
abbrev Table.Val : Table L → Type | hash z => z.Val | mac _ => Word | hidden _ S => (S → Streams L) × Short
/-- Each value is uniform. -/
def Table.law : (z : Table L) → PMF z.Val
  | hash (.eta ..) | hash (.mask ..) | hash (.digit ..) | hash (.pad ..) | hash (.sub ..) | hash (.view ..) | mac _ | hidden .. => unif _

/-! ## Pieces -/
variable (L) in
/-- All streams of a batch, by piece and signer. -/
abbrev Seeds := Piece → ℕ → Streams L
/-- `[a]_K`, the sum over the signers. -/
def Seeds.total {M : Type} [AddCommMonoid M] (σ : Seeds L) (S : Finset ℕ) (K : Piece) (f : Streams L → M) : M := ∑ j ∈ S, f (σ K j)
/-- The share of signer `j`, the sum over the pieces. -/
def Seeds.share {M : Type} [AddCommMonoid M] (σ : Seeds L) (j : ℕ) (f : Streams L → M) : M := ∑ K, f (σ K j)
/-- `X = ξ + q ((u - ξ) mod 8)`. -/
def point (ξ : Vec 5 Fq) (u : Top) : NoncePiece := fun i => ((ξ i).val + q * (u i - (ξ i).val).val : ℕ)
/-- The values of an attempt: the pieces of its nonce with their rounding, its own pieces, the masks `η` and the pads under which `V` or `ξ'` is handed off. -/
structure Parts where
  (X : Piece → NoncePiece := 0) (g : Top := 0) (P : Piece → AttemptPiece := 0) (eta : Piece → High := 0) (pad : Piece → Vec 6 Fq := 0)
/-- `w~₁ = w₁ + η_A + η_B + η_C`. -/
def Parts.masked (v : Parts) (A : Mat) : High := w1Of (x's A v.X (fun K => maskImage A (v.P K)) fun K => dither'Of (v.P K)) + ∑ K, v.eta K

/-! ## The hand-off -/
/-- The pieces that a role holds. -/
def held (r : Role) : Finset Piece := univ.erase (lackedBy r)
/-- The pieces whose corrections a role sends. -/
def sends (r : Role) : Finset Piece := if r = 0 then {0, 1} else {2}
/-- The pieces that the part of role `r` covers in lock `K`. -/
def covers (r : Role) (K : Piece) : Finset Piece := if r = 0 then {0, 1} else if K ≠ 2 then {2} else if r = 1 then {0, 2} else {1}
def dot (K x : Long L) : L.F := ∑ n, K.1 n * x.1 n + ∑ I, K.2 I * x.2 I
def dot₂ (M δ : L.F × L.F) : L.F := M.1 * δ.1 + M.2 * δ.2
/-- `⟨ĉ, σ⟩`. -/
def along (c : Chal) (σ : Fin 256 → L.F) : L.F := ∑ n, L.slot c n • σ n
variable (L) in
/-- The rows of one helper: the corrections of `s₁` and of `V` (or `ξ'`), its parts of the tags on the key and on each attempt, and the sums `M`. -/
structure Rows where
  (s : Vec 5 Fq) (v : Ix → Vec 6 Fq) (sigma : Piece → Fin 256 → L.F) (tau : Piece → Ix → L.F) (view : Piece → L.F × L.F)
set_option synthInstance.maxSize 100000 in
instance : Fintype (Rows L) := Fintype.ofEquiv _ (proxy_equiv% Rows L)
instance : Inhabited (Rows L) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- What role `r` sends of these, for `n` attempts. All else is zero. -/
def Rows.trim (u : Rows L) (r : Role) (n : ℕ) : Rows L where
  s := u.s
  v t := if t.val < n then u.v t else 0
  sigma K := if K ∈ held r then u.sigma K else 0
  tau K t := if K ∈ held r ∧ t.val < n then u.tau K t else 0
  view K := if K ∈ held r ∧ r ≠ 0 then u.view K else 0
section Messages
variable (pk : Key) (rq : Request) (σ : Seeds L)
/-- `v_I`, from the piece `s` of `s₁`, with `s₂ = [I = C] t - A s`. -/
def keyPacked (I : Piece) (s : Vec 5 Fq) : Fin 256 → L.F := L.pack (8 • s, -(16 • ((if I = 2 then pk.2 else 0) - pk.1.2.app s)))
/-- `x_I` of attempt `t`. -/
def packed (v : Parts) (t : Ix) (I : Piece) : Long L :=
  (L.pack (xi (v.X I), xi' pk.1.2 v.g I (v.X I) (v.P I)), Pi.single I (σ.total rq.pool.signers I (·.reta t)))
/-- The hand-off of role `r`, from the pieces of `s₁` and the values of the attempts. Each part of a tag is masked by the streams of both pieces of its holder. -/
def rowsOf (key : Piece → Vec 5 Fq) (v : Ix → Parts) (r : Role) : Rows L := let S := rq.pool.signers
  Rows.trim (r := r) (n := rq.plan.attempts.length) {
    s := ∑ I ∈ sends r, (key I - σ.total S I (·.s))
    v t := ∑ I ∈ sends r, ((if rq.pool.form = .bare then xi' pk.1.2 (v t).g I ((v t).X I) ((v t).P I) else stored pk.1.2 ((v t).X I) ((v t).P I)) - (v t).pad I)
    sigma K := (σ.total S K (·.key)).1 * ∑ I ∈ covers r K, keyPacked pk I (key I) - ∑ I ∈ held r, σ.total S I (·.sigma K r)
    tau K t := dot (σ.total S K (·.key)) (∑ I ∈ covers r K, packed pk rq σ (v t) t I) - ∑ I ∈ held r, σ.total S I (·.tau K r t)
    view K := σ.total S K (·.view) }

/-! ## The messages of signer `j` -/
variable (j : ℕ)
/-- `ψ_j = ξ_j + 8 c s_j`, where `σ'` holds the streams of the batch that made nonce number `n`. -/
def response (σ' : Seeds L) (n : Ix) (c : Chal) : Vec 5 Fq := σ'.share j (·.xi n) + 8 • scale c (σ.share j (·.s))
/-- The sum of the four streams of `j` for the two parts of lock `K`. -/
def partShare {M : Type} [AddCommMonoid M] (K : Piece) (f : Role → Streams L → M) : M := ∑ r with K ∈ held r, ∑ I ∈ held r, f r (σ I j)
/-- `τ_j + ⟨ĉ, σ_j⟩` for lock `K`. -/
def tagShare (t : Ix) (c : Chal) (K : Piece) : L.F := partShare σ j K (fun r y => y.tau K r t) + along c (partShare σ j K fun r y => y.sigma K r)
/-- `⟨K_j, x'⟩ + ⟨M_j, δ⟩`, for the values `v` and seeds `R` that the signer was told. -/
def toldShare (v : ModPair) (R : Piece → L.F) (δ : L.F × L.F) (K : Piece) : L.F := dot (σ K j).key (L.pack v, R) + dot₂ (σ K j).view δ
/-- The two values for lock `K`, where `l` is the tag less what was told. -/
def locked (σ' : Seeds L) (t n : Ix) (K : Piece) (l : L.F) : L.F × L.F := ((σ K j).rm t + l, (σ' K j).ru n + 2 * l)
end Messages

end StagedHelpers
