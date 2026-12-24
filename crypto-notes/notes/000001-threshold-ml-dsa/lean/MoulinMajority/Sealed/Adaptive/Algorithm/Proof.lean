import MoulinMajority.Sealed.Adaptive.Algorithm.Statement
import MoulinMajority.Sealed.Adaptive.Proof.CountsGains
import MoulinMajority.Sealed.Adaptive.Proof.More
import MoulinMajority.Sealed.Algorithm.Proof
/-! # The shape of the reduction with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Shape
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof MoulinMajority.Reduction
open MoulinMajority.Adaptive.Sessions (types Room)
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed.Shape (circuit_of nma_tables)
open MoulinMajority.KeyOnly (kinds_comp none_kind flat_ora ans_kind leads_for leads_low made_solver passes_one passes_core passes_sis coreFor solverFor solver forger_eq)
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

/-- What is used of a solver over ideal channels, whose last step makes z more calls. -/
def Low (L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β) (F : Attacker G Win → I' → Prog Bytes (fun _ => Out) β)
    (low : L.σ → T × (Bytes → Option Out)) (z : ℕ) : Prop :=
  (∀ B, F B = L.run B) ∧ (∃ ans Inv, L.Reads Act.isOra (fun _ => true) low ans (max · 1) ∧
    Paced L Act.isOra (Sum.elim (fun _ => true) fun _ => true) (fun _ => Inv) 4522 4522 (fun _ => 4522 + z) ∧ ∀ s, Inv s → Written G.caps (low s).2) ∧
  Uniform L.ν KeyOnly.kinds ∧ Forwards L Act.isOra fun _ => true
variable {L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β} {F} {low : L.σ → T × (Bytes → Option Out)}
theorem low_of (run : ∀ B, F B = L.run B) (h : Hop.Shaped L Act.isOra (fun _ => true) (fun s => ((), (), low s)) (Written G.caps ·.2.2.2) (max · 1) 4522 1 False)
    (u : Uniform L.ν KeyOnly.kinds) (fw : Forwards L Act.isOra fun _ => true) : Low L F low 0 :=
  let ⟨ans, Inv, r, s, f, _⟩ := h
  ⟨run, ⟨fun t => ans ((), (), t), Inv, ⟨r.host, fun t => r.weigh ((), (), t)⟩, ⟨s.first, fun x t _ => s.host x t, fun a t _ => s.last a t, fun _ _ => id⟩, f⟩, u, fw⟩
theorem Low.signing {L : Common.Layer Unit (Act.Reply (G := G)) Win (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Pair} {F} {low : L.σ → T × (Bytes → Option Out)}
    (h : Low L F low 0) (pre) : Low (thenSigning L pre) (fun B => Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => F B (k.1.2, k.2)) (low ·.1) (2 ^ 18 + 2) := by
  obtain ⟨run, ⟨ans, Inv, r, s, f⟩, u, fw⟩ := h
  obtain rfl : F = L.run := funext run
  exact ⟨fun B => (Signer.run_signing B).symm, ⟨ans, fun t => Inv t.1, ⟨fun t x hx => (congrArg (Functor.map _) (r.host t.1 x hx)).trans (Functor.map_map ..), r.weigh⟩,
    ⟨fun i => Law.spends_map.2 (s.first _), fun x t j hx ht => Law.spends_map.2 (s.host x t.1 j hx ht),
      fun a t j ht => calls_add (s.last a t.1 j ht) fun key => Signer.calls_below (Signer.calls_sign pre _ key t.2), fun _ _ => id⟩, fun t => f t.1⟩, u,
    fun x t hx => (fw x t.1 hx).imp (fun ⟨v, e⟩ => ⟨v, congrArg (Functor.map _) e⟩) fun ⟨y, ty, hy, e⟩ => ⟨y, ty, hy, congrArg (Functor.map _) e⟩⟩
theorem behind (pick : Pick D α Win) (hG : G.Fit) (room : Room D.driver n₀ M₀ S₀ M) {z own} (h : Low L F low z)
    (l : ∀ N, calls G n₀ M₀ N + z ≤ own N) : Solves (bothBy D pick) id L F low own := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft⟩, u, fw⟩ := h
  obtain ⟨ans', r'⟩ := both_reads pick
  have e : (fun A => F ((bothBy D pick).run A)) = ((bothBy D pick).comp L).run := funext fun A => (run _).trans (composes ..).symm
  have fees : Fees (G := G) cost (fun _ => True) 1 4522 2 := by constructor <;> intros <;> first | exact le_rfl | rfl | exact (if_neg ‹_›).le
  let w : Bytes ⊕ (bothBy D pick).Z ⊕ L.Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have ew : (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) = fun x : Bytes ⊕ L.Z => (Sum.elim (fun _ => true) (fun _ => true) x).toNat :=
    funext fun x => by cases x <;> rfl
  have all : Saves ((bothBy D pick).comp L) Threshold.Move.isOracle w (fun s m => ∃ a b, Funded 1 1 4522 2 s.1 a ∧ Inv s.2 ∧ b + a ≤ m)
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
  unfold Sealed.Solves; rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => Written G.caps d.2.2) _ kinds _ _ 1 (Made.reads_comp r' r)
    (fun A N i hN => saves_wrap all (fun s _ ⟨_, _, _, v, _⟩ => ft _ v) hN ?_ i)
    ⟨fun | .inl (.inr z) => flat_cell z | .inr z => u.1 z, fun | .inl (.inr z) => cell_kind z | .inr z => List.mem_append_left _ (u.2 z)⟩
    (Hop.small_of_kinds kinds (fun β m => ?_) fun x h => ?_) (Hop.small_const Out) (.inr (.inr ⟨KeyOnly.Forwards.comp (both_forwards pick) fw, le_rfl⟩))⟩
  · have : fee G 1 4522 2 + again G 1 = 276 * G.n + 138208 + 4522 * 391 := by unfold fee again; omega
    refine le_trans ?_ (l N)
    rw [this, calls]; omega
  · simp only [kinds, KeyOnly.kinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · rcases x with (z | z) | _ | _ | _ <;> try cases h
    exacts [List.mem_append_left _ (ans_kind z), point_kind z]

/-! ## The solvers -/
theorem low_forger (all κ) : Low (forgingFalls G all κ) (forgerFalls G all κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 ∧
    Low (forgingLight G all κ) (forgerLight G all κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 :=
  ⟨low_of (forger_of profilesFalls G all κ).choose_spec.1 (joinedFalls κ (leads_falls profilesFalls all) (leads_for _)
      (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl) (forger_of profilesFalls G all κ).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (passes_falls all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))),
    low_of ((Light.algorithms G κ).1 all).choose_spec.1 (joinedFalls κ (Light.leads_light all) (leads_for _)
      (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl) ((Light.algorithms G κ).1 all).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (Light.passes_light all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))))⟩
theorem low_finder (κ) : Low (findingFalls G κ) (fun B => KeyOnly.finder G.caps (seenFrom G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 ∧
    Low (findingLight G κ) (fun B => KeyOnly.finder G.caps (seenLight G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 :=
  ⟨low_of (finder_of profilesFalls G κ).choose_spec.1 (joinedFalls κ (leads_falls profilesFalls true) (leads_low _)
      (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl) (finder_of profilesFalls G κ).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (passes_falls true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))),
    low_of (fun B => by simp only [findingLight, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, Light.run_trimmed]; rfl) (joinedFalls κ (Light.leads_light true) (leads_low _)
      (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl) (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
      (KeyOnly.Forwards.comp (Light.passes_light true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _))))⟩
theorem forger : ForgerIsAlgorithm := fun G _ D n₀ M₀ _ _ κ hG room => by
  have l (N) := (Nat.add_zero (calls G n₀ M₀ N)).le
  have a := behind (forged D) hG room (low_forger false κ).1 l
  have b := behind (forged D) hG room (low_forger false κ).2 l
  exact ⟨a, b⟩
theorem solvers : SolversAreAlgorithms := fun G _ D n₀ M₀ _ _ κ pre hG room => by
  have l (N) := (Nat.add_zero (calls G n₀ M₀ N)).le
  have a := behind (naming D) hG room (low_finder κ).1 l
  have b := behind (naming D) hG room ((low_finder κ).1.signing pre) fun _ => le_rfl
  have a' := behind (naming D) hG room (low_finder κ).2 l
  have b' := behind (naming D) hG room ((low_finder κ).2.signing pre) fun _ => le_rfl
  exact ⟨⟨a, b⟩, a', b'⟩
theorem forgerIn : ForgerInBound := fun G V D n₀ M₀ S₀ M κ _ _ _ _ _ hG room s c =>
  ⟨circuit_of (forger G V D n₀ M₀ S₀ M κ hG room).1 s c fun _ => nma_tables,
    circuit_of (forger G V D n₀ M₀ S₀ M κ hG room).2 s c fun _ e => (light G κ _ false [] hG).1.symm.trans (nma_tables e)⟩
theorem signerIn : SignerInBound := fun G V D n₀ M₀ S₀ M κ pre _ _ _ _ _ hG room s c =>
  have ⟨⟨_, b⟩, _, b'⟩ := solvers G V D n₀ M₀ S₀ M κ pre hG room
  ⟨circuit_of b s c fun _ e => congrArg (· + _) (nma_tables e),
    circuit_of b' s c fun _ e => congrArg (· + _) ((light G κ _ true pre hG).2.symm.trans (nma_tables e))⟩
end MoulinMajority.Adaptive.Sealed.Shape
