import MoulinMajority.Sealed.Adaptive.OnBytes.Algorithm.Statement
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsGains
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Counts
import MoulinMajority.Sealed.Adaptive.Algorithm.Proof
import MoulinMajority.Sealed.OnBytes.Algorithm.Proof
/-! # The shape of the relay and of the reduction with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Shape
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof MoulinMajority.Reduction
open MoulinMajority.Adaptive.Sessions (types Room)
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed.OnBytes.Shape (circuit_of nma_tables)
open MoulinMajority.Adaptive.Sealed.Shape (low_forger low_finder)
open MoulinMajority.KeyOnly (ans_kind)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {V α β I' T : Type} {D : Form G V} {n₀ M₀ S₀ M : ℕ}

section
variable {I Q Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem owe_of {c : Q → Bool} {p : Prog Q R α} {n U} (h : Law.Spends c p n U) : Owe (fun x => (c x).toNat) p n U := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {L : Common.Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {Has : L.σ → ℕ → Prop} {v k z : ℕ}
theorem saves_wrap (h : Saves L o (fun x => (c x).toNat) Has v k z) {data : L.σ → T} {fits ans} (hf : ∀ s m, Has s m → fits (data s)) {A : I → Prog Q R α} {N n}
    (hN : Common.Sends o A N) (l : v + (k * N + z) ≤ n) (i) : Law.Spends c (L.first i) n fun y m => (L.wrap fits ans data i).Own o c (A y.1) y.2 m := by
  have (p : Prog Q R α) : ∀ M s m n, Law.Calls (!o ·) p M → Has s m → m + (k * M + z) ≤ n → (L.wrap fits ans data i).Own o c p s n := by
    induction p with
    | ret y => exact fun M s m n _ i l => ⟨hf s m i, Law.calls_mono (h.last y s m i).calls (by omega)⟩
    | draw d f ih => exact fun M s m n v i l b hb => ih b M s m n (v b hb) i l
    | ask x f ih =>
      intro M s m n v j l
      show if o x then fits (data s) ∧ ∀ r, (L.wrap fits ans data i).Own o c (f r) s n
        else Law.Spends c (L.host x s) n fun r m => (L.wrap fits ans data i).Own o c (f r.1) r.2 m
      split_ifs with w
      · exact ⟨hf s m j, fun r => ih r M s m n (by simpa [w] using v.2 r) j l⟩
      have : 1 ≤ M := by simpa [w] using v.1
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [Nat.mul_succ] at l
      exact ((h.host x s m w j).up (by omega) fun y a b i' e => ih y.1 M y.2 a b (by simpa [w] using v.2 y.1) i' (by omega)).spends
  exact ((h.first i).up (by omega) fun y a b i' e => this _ N y.2 a b (hN y.1) i' (by omega)).spends
end

/-! ## The routine -/
abbrev Kept (G : Setup) := Vault G × List ((Label × Mark × Dig × Party G) × Stream) × List (Dig × Party G × Party G × Mark) × Shelf G
/-- A state with the data t. -/
def filled (D : Form G V) (t : Kept G) : Books D × Shelf G := ({ (some_books D).some with vault := t.1, pads := t.2.1, left := t.2.2.1 }, t.2.2.2)
theorem bare_reads (pick : Pick D α β) : (bareBy D pick).Reads Threshold.Move.isOracle Act.isOra (fun s => ((s.1.vault, s.1.pads, s.1.left, s.2) : Kept G))
    (fun t x => Prod.fst <$> (bareBy D pick).host x (filled D t)) (max · 1) := by
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · have e : Prod.fst <$> (bareBy D pick).host x (filled D (s.1.vault, s.1.pads, s.1.left, s.2)) = Prod.fst <$> (bareBy D pick).host x s := by
      rcases x with (z | x) | _ | _ | _ <;> try cases u
      · rfl
      have (b : Books D) : Prod.fst <$> (fun r : (x.Ans × Books D) × Shelf G => (r.1.1, r.1.2, r.2)) <$> (((·, b) <$> s.1.ask x).serve route s.2) =
          Prod.fst <$> (s.1.ask x).serve route s.2 := by
        rw [map_eq_pure_bind (·, b), Signer.serve_then, Functor.map_map, _root_.map_bind, map_eq_pure_bind]; rfl
      exact (this _).trans (this _).symm
    rw [e]
    obtain ⟨_, e⟩ | ⟨_, _, _, e⟩ := bare_forwards (pick := pick) x s u <;> rw [e] <;> rfl
  · obtain ⟨f, e, w⟩ := bare_profile (pick := pick) x (filled D t) u
    rw [e, Functor.map_map, id_map']
    exact w k
theorem both_reads (pick : Pick D α β) : ∃ ans, (bothBy D pick).Reads Threshold.Move.isOracle Act.isOra (fun s => kept s) ans (max · 1) :=
  have r := Made.reads_comp (L := replayer D α) (data := fun _ => ()) (ans := fun _ x => .ask (.inl x) .ret) (c := id)
    ⟨fun s x u => replayer_oracle x s u, fun _ _ _ u => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩ (bare_reads pick)
  ⟨fun _ => _, r.host, fun t => r.weigh ((), t)⟩
theorem both_forwards (pick : Pick D α β) : KeyOnly.Forwards (bothBy D pick) Threshold.Move.isOracle Act.isOra :=
  KeyOnly.Forwards.comp (fun x s u => .inr ⟨.inl x, rfl, u, replayer_oracle x s u⟩) bare_forwards

/-! ## The counts -/
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ
  | .inl x => if x.1.isOra then 1 else 4522
  | .inr (.showSeed ..) | .inr (.addSeeds ..) | .inr (.setStreams ..) | .inr (.setDither ..) | .inr (.fall _) => 0
  | .inr _ => 2
theorem pay_read (c : Cell G) {n} (h : 1 ≤ n) : Pay (fun _ => 1) (read c) n fun _ => True := .ask c id h fun _ => trivial
theorem pay_serve (x : Aid G) (u : Shelf G) : Pay (fun _ => 1) (x.serve u) (cost (.inr x)) fun _ => True := by
  by_cases a : x.Answers
  · obtain ⟨p, ⟨_, rfl⟩ | ⟨c, _, rfl⟩, e⟩ := serve_single x a u <;> rw [e]
    exacts [.ret trivial, .ask c _ (by cases x <;> first | exact one_le_two | exact a.elim) fun _ => trivial]
  cases x with
  | cell c => exact .map _ (pay_read c one_le_two)
  | ask | runKey | seedsOf => exact (a trivial).elim
  | bindKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_read _ one_le_two), .ret trivial]
  | showKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_read _ one_le_two), .ret trivial]
  | bindSeed =>
    rw [Aid.serve]; split_ifs
    exacts [Pay.bind (n := 1) (m := 1 + 0) (pay_read _ le_rfl) fun _ _ => Pay.bind (pay_read _ le_rfl) fun _ _ => .ret trivial, .ret trivial]
  | dither x salt c =>
    rw [Aid.serve]; split_ifs
    swap; · exact .ret trivial
    refine .map _ ?_
    rw [Shelf.dither]; cases u.dithers.lookup (x, salt, c); exacts [pay_read _ one_le_two, .ret trivial]
  | setDither => rw [Aid.serve]; split_ifs; exacts [.ret trivial, .map _ fun _ _ => trivial]
  | _ => exact .ret trivial
theorem point_kind (x : Point G) : x.Ans ∈ kinds := by
  cases x with
  | keyed _ u => cases u <;> simp [kinds]
  | _ => simp [kinds]
theorem cell_kind (c : Cell G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact point_kind x
  | beside _ _ x => exact point_kind x
  | _ => simp [kinds]
theorem flat_point : Flat (Point.law (G := G)) := fun x => by
  cases x with
  | keyed _ u => cases u <;> exact ⟨_, inferInstance, rfl⟩
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem flat_cell : Flat (Cell.law (G := G)) := fun c => by
  cases c with
  | base x => exact flat_point x
  | beside _ _ x => exact flat_point x
  | _ => exact ⟨_, inferInstance, rfl⟩

theorem flat_fun : Flat Fun.law := fun f => by cases f <;> exact ⟨_, inferInstance, rfl⟩
theorem fun_kind (f : Fun) : f.Ans ∈ kinds := by cases f <;> simp [kinds]

/-! ## The relay -/
theorem relay_reads (N : Setting G V) : (relay N α).Reads Threshold.Move.isOracle Threshold.Move.isOracle (fun _ => ())
    (fun _ x => Prod.fst <$> (relay N α).host x ([] : List KeyInfo)) (· + 1) := by
  have e (z) : (Prod.fst <$> (relay N α).host (.oracle z) ([] : List KeyInfo)) = (back N z).via (asMove N) :=
    (Functor.map_map ..).trans (id_map' _)
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x with
    | oracle z => rw [e]; rfl
    | _ => cases u
  · cases x with
    | oracle z => rw [e]; exact (twice_back N z).weigh k
    | _ => cases u
theorem relay_saves (N : Setting G V) {w : Threshold.Move (layered N.form) ⊕ Fun ⊕ Point G → ℕ} {k} (h₁ : ∀ z, w (.inl (.oracle z)) ≤ 1) (h₂ : ∀ c, w (.inr c) ≤ 1)
    (h₃ : ∀ x, ¬ x.isOracle → w (.inl x) ≤ k) : Saves (relay N α) Threshold.Move.isOracle w (fun _ _ => True) 0 (8 + k) 0 := by
  have two {β} {p : Broads G β} (h : Twice p) : Pay w (p.via (asMove N)) 2 fun _ => True := by
    cases h with
    | below z => exact .ask (Sum.inl (Threshold.Move.oracle z)) _ ((h₁ z).trans one_le_two) fun _ => trivial
    | side c => exact .ask (Sum.inr c) _ ((h₂ c).trans one_le_two) fun _ => trivial
    | both z c => exact ⟨(h₁ z).trans one_le_two, fun _ => ⟨by have := h₁ z; have := h₂ c; omega, fun _ => trivial⟩⟩
  refine ⟨fun _ => trivial, fun x s m u _ => Pay.owe (P := fun _ => True) (n := 8 + k) ?_ (Nat.le_add_left ..) fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  cases x with
  | oracle z => exact (u rfl).elim
  | corrupt i => exact .ask (Sum.inl (Threshold.Move.corrupt i)) _ ((h₃ (.corrupt i) nofun).trans (Nat.le_add_left ..)) fun _ => trivial
  | ideal _ x => exact x.elim
  | step i run x =>
    refine Pay.bind (P := fun _ => True) ?_ fun o _ => .ask (Sum.inl (Threshold.Move.step i run o)) _ (h₃ (.step i run o) nofun) fun _ => trivial
    cases x with
    | inl => exact .ret trivial
    | inr b => exact .map _ (via_both .. ▸ (Pay.ofCalls (w := fun _ => 2) (k := 2) (order_calls s b) fun _ => le_rfl).via fun z => two (twice_back N z))

/-! ## The solvers -/
/-- What the count needs of a composed layer. Its routine makes at most two calls, and the layer pays v first, k for each message and z at the end. -/
def Parts {I Q : Type} {R : Q → Type} (L : Common.Layer I R α I' (fun _ : Bytes => Out) β) (o : Q → Bool) (data : L.σ → T) (fits : T → Prop) (v k z : ℕ) : Prop :=
  (∃ ans c, c 1 = 2 ∧ L.Reads o (fun _ => true) data ans c) ∧
  (∃ Has, Saves L o (fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat) Has v k z ∧ ∀ s m, Has s m → fits (data s)) ∧ Uniform L.ν kinds
theorem Parts.grows {I Q : Type} {R : Q → Type} {L : Common.Layer I R α I' (fun _ : Bytes => Out) β} {o} {data : L.σ → T} {fits v k z own} (h : Parts L o data fits v k z)
    (sm : ∀ x, o x → R x ∈ kinds) (l : ∀ K, v + (k * K + z) ≤ own K) : ∃ ans, Growing L o (fun _ => true) L.run data (fun _ => fits) ans kinds 2 own 4 := by
  obtain ⟨⟨ans, c, e, r⟩, ⟨Has, s, ft⟩, u⟩ := h
  refine ⟨ans, e ▸ grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => fits) _ kinds c _ 4 r (fun A K i hK => saves_wrap s ft hK (l K) i) u
    (Hop.small_of_kinds kinds (fun β m => ?_) sm) (Hop.small_const Out) (.inl (by omega))⟩
  simp only [kinds, KeyOnly.kinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
/-- A layer in front that keeps no state and no private oracle, passes each call of an oracle on, and sends at most one message for a message. -/
theorem Parts.front {I Q I₀ Q₀ α₀ : Type} {R : Q → Type} {R₀ : Q₀ → Type} {L : Common.Layer I R α I' (fun _ : Bytes => Out) β} {o} {data : L.σ → T} {fits v k z}
    (h : Parts L o data fits v k z) (P : Common.Layer I₀ R₀ α₀ I R α) {o₀ ans} (r₀ : P.Reads o₀ o (fun _ => ()) ans id) (none : P.Z → False)
    (s₀ : ∀ w : Q ⊕ P.Z → ℕ, (∀ x, ¬ o x → w (.inl x) ≤ k) → Saves P o₀ w (fun _ _ => True) 0 k 0) : Parts (P.comp L) o₀ (fun s => data s.2) fits v k z := by
  obtain ⟨⟨ans, c, e, r⟩, ⟨Has, s, ft⟩, u⟩ := h
  have pay {γ : Type} {p : Prog (Bytes ⊕ L.Z) (Two (fun _ => Out) L.V) γ} : ∀ {n}, Law.Plain (Sum.elim (fun _ => true) fun _ => true) p n →
      Pay (fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat) p n fun _ => True := by
    induction p with
    | ret a => exact fun _ => trivial
    | draw => exact False.elim
    | ask x f ih => exact fun v => ⟨(Bool.toNat_le _).trans v.2.1, fun y => (ih y (v.2.2 y)).up (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
  let w : Bytes ⊕ P.Z ⊕ L.Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have ew : (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) = fun x : Bytes ⊕ L.Z => (Sum.elim (fun _ => true) (fun _ => true) x).toNat :=
    funext fun x => by cases x <;> rfl
  have all := Saves.comp (w := w) (j := 2) (s₀ _ fun x v => (if_neg v).le) (ew ▸ s) fun x t v => by
    rw [ew, r.host t x v]; exact .map _ ((pay (e ▸ Made.weigh_plain (r.weigh _ x 1 v))).mono le_rfl fun _ _ => rfl)
  have r' := Made.reads_comp r₀ r
  rw [Nat.add_zero, Nat.zero_add] at all
  exact ⟨⟨_, _, e, r'.host, fun t => r'.weigh ((), t)⟩, ⟨_, all, fun t _ ⟨_, _, _, v, _⟩ => ft _ _ v⟩,
    fun | .inl x => (none x).elim | .inr x => u.1 x, fun | .inl x => (none x).elim | .inr x => u.2 x⟩
variable {L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β} {F} {low : L.σ → T × (Bytes → Option Out)}
theorem parts (N : Setting G V) (pick : Pick N.form α Win) (hG : G.Fit) (room : Room N.form.driver n₀ M₀ S₀ M) {z} (h : Sealed.Shape.Low L F low z) :
    ∃ v k u, Parts ((relay N α).comp ((bothBy N.form pick).comp L)) Threshold.Move.isOracle (fun s => (kept s.2.1, low s.2.2)) (Written G.caps ·.2.2) v k u ∧
      ∀ K, v + (k * K + u) ≤ calls G n₀ M₀ K + z := by
  obtain ⟨-, ⟨ans, Inv, r, st, ft⟩, u, fw⟩ := h
  obtain ⟨ans', r'⟩ := both_reads pick
  have fees : Fees (G := G) cost (fun _ => True) 1 4522 2 := by constructor <;> intros <;> first | exact le_rfl | rfl | exact (if_neg ‹_›).le
  let w : Bytes ⊕ (bothBy N.form pick).Z ⊕ L.Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have ew : (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) = fun x : Bytes ⊕ L.Z => (Sum.elim (fun _ => true) (fun _ => true) x).toNat :=
    funext fun x => by cases x <;> rfl
  have all : Saves ((bothBy N.form pick).comp L) Threshold.Move.isOracle w (fun s m => ∃ a b, Funded 1 1 4522 2 s.1 a ∧ Inv s.2 ∧ b + a ≤ m)
      (4522 + (4522 * M₀ + 1 * n₀ + 4522)) (fee G 1 4522 2 + again G 1) (4522 + (4522 + z)) := by
    refine Saves.comp (o' := Act.isOra) (j := 1) (k' := 4522) (Has' := fun s _ => Inv s)
      (both_saves (pick := pick) (j := 1) fees hG (Pay.both_calls (j := 1) (k := 4522) room.2.2.1 (.inr room.2.1)) (fun x s => ?_) fun y v => ?_) ?_ fun x s v => ?_
    · rcases x with x | x
      exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr y) id le_rfl fun _ => trivial]
    · rcases y with y | y
      exacts [(if_pos v).le, le_rfl]
    · rw [ew]
      exact ⟨fun i => owe_of (st.first i), fun x s m v i => (owe_of (st.host x s 0 v i)).up (Nat.le_add_left ..) fun _ _ _ i _ => i,
        fun a s m i => (Pay.ofCalls (k := 1) (st.last a s 0 i) fun _ => (Nat.mul_one _).ge).up (by omega), fun _ _ _ i _ => i⟩
    · rw [ew]
      obtain ⟨_, e⟩ | ⟨y, _, _, e⟩ := fw x s v <;> rw [e]
      exacts [.ret rfl, .ask y _ (Bool.toNat_le _) fun _ => rfl]
  let w₀ : Bytes ⊕ (relay N α).Z ⊕ ((bothBy N.form pick).comp L).Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have e₀ : (Sum.elim (fun x => w₀ (.inl x)) fun z => w₀ (.inr (.inr z))) = w := funext fun x => by cases x <;> rfl
  have whole := Saves.comp (w := w₀) (j := 1) (relay_saves (α := α) N (k := fee G 1 4522 2 + again G 1) (fun _ => le_rfl) (fun _ => le_rfl) fun x v => (if_neg v).le)
    (e₀ ▸ all) fun x s v => by
      obtain ⟨_, e⟩ | ⟨y, _, _, e⟩ := KeyOnly.Forwards.comp (both_forwards pick) fw x s v <;> rw [e, e₀]
      exacts [.ret rfl, .ask y _ (Bool.toNat_le _) fun _ => rfl]
  have r₀ := Made.reads_comp (relay_reads (α := α) N) (Made.reads_comp r' r)
  refine ⟨_, _, _, ⟨⟨_, _, rfl, r₀.host, fun t => r₀.weigh ((), t)⟩, ⟨_, whole, fun s _ ⟨_, _, _, ⟨_, _, _, v, _⟩, _⟩ => ft _ v⟩,
    fun | .inl (.inl f) => flat_fun f | .inl (.inr x) => flat_point x | .inr (.inl (.inr z)) => flat_cell z | .inr (.inr z) => u.1 z,
    fun | .inl (.inl f) => fun_kind f | .inl (.inr x) => point_kind x | .inr (.inl (.inr z)) => cell_kind z | .inr (.inr z) => List.mem_append_left _ (u.2 z)⟩, fun K => ?_⟩
  have : 8 + (fee G 1 4522 2 + again G 1) = 276 * G.n + 138219 + 4522 * 391 := by unfold fee again; omega
  rw [this, calls]; omega
theorem behind (N : Setting G V) (pick : Pick N.form α Win) (hG : G.Fit) (room : Room N.form.driver n₀ M₀ S₀ M) {z own} (h : Sealed.Shape.Low L F low z)
    (l : ∀ K, calls G n₀ M₀ K + z ≤ own K) : Solves N (bothBy N.form pick) id L F low own := by
  obtain ⟨v, k, u, p, b⟩ := parts N pick hG room h
  have e : (fun A => F ((bothBy N.form pick).run ((relay N α).run A))) = ((relay N α).comp ((bothBy N.form pick).comp L)).run :=
    funext fun A => ((h.1 _).trans (composes ..).symm).trans (composes ..).symm
  unfold OnBytes.Solves; rw [e]
  refine p.grows (fun x h => ?_) fun K => (b K).trans (l K)
  rcases x with (z | f | z) | _ | _ | _ <;> try cases h
  exacts [List.mem_append_left _ (ans_kind z), fun_kind f, point_kind z]
theorem forger : ForgerIsAlgorithm := fun G _ N n₀ M₀ _ _ κ hG room => by
  have l (K) := (Nat.add_zero (calls G n₀ M₀ K)).le
  have a := behind N (forged N.form) hG room (low_forger false κ).1 l
  have b := behind N (forged N.form) hG room (low_forger false κ).2 l
  exact ⟨a, b⟩
theorem solvers : SolversAreAlgorithms := fun G _ N n₀ M₀ _ _ κ pre hG room => by
  have l (K) := (Nat.add_zero (calls G n₀ M₀ K)).le
  have b := behind N (naming N.form) hG room (low_finder κ).1 l
  have c := behind N (naming N.form) hG room ((low_finder κ).1.signing pre) fun _ => le_rfl
  have b' := behind N (naming N.form) hG room (low_finder κ).2 l
  have c' := behind N (naming N.form) hG room ((low_finder κ).2.signing pre) fun _ => le_rfl
  exact ⟨⟨b, c⟩, b', c'⟩
theorem forgerIn : ForgerInBound := fun G V N n₀ M₀ S₀ M κ _ _ _ _ _ hG room s c =>
  ⟨circuit_of (forger G V N n₀ M₀ S₀ M κ hG room).1 s c fun _ => nma_tables,
    circuit_of (forger G V N n₀ M₀ S₀ M κ hG room).2 s c fun _ e => (Sealed.light G κ _ false [] hG).1.symm.trans (nma_tables e)⟩
theorem signerIn : SignerInBound := fun G V N n₀ M₀ S₀ M κ pre _ _ _ _ _ hG room s c =>
  have ⟨⟨_, b⟩, _, b'⟩ := solvers G V N n₀ M₀ S₀ M κ pre hG room
  ⟨circuit_of b s c fun _ e => congrArg (· + _) (nma_tables e),
    circuit_of b' s c fun _ e => congrArg (· + _) ((Sealed.light G κ _ true pre hG).2.symm.trans (nma_tables e))⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Shape
