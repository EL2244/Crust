import MoulinHelped.Counted.Proof.Forgery.LawAt
import MoulinHelped.Counted.Proof.Forgery.LawSame
import MoulinHelped.Counted.Proof.Forgery.Up
import MoulinHelped.Counted.Proof.KeyOnly.Cert
import MoulinHelped.Proof.KeyOnly.RowTop
open Common Cost Shared.Gauss MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Counted.Forgery MoulinHelped.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.KeyOnly
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Resend (resends_move resends_ask)
open MoulinHelped.KeyOnly (coreFor forger)
open Common (Sends)
open Common.Hop (tools)
open Quantum (Same)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

section
variable (M : ℕ)
abbrev innerL (G : Setup) := limited' (Programs.split (coreFor G.caps) Piece.law oraWay) MoulinMajority.IdealSigner.Call.isOra (2 ^ 21 * (M + 2)) noBox
abbrev upChain (κ : ℕ) :=
  (((((wireL k M Win).comp (vault true (Party G → Bytes) Win)).comp (Forgery.relayL k M)).comp (simL M G)).comp (oneL M G κ)).comp (innerL M G)
abbrev handL (G : Setup) := limited' (handing G.caps) Ask.isOra (2 ^ 22 * (M + 2)) noAsk
abbrev koChain (κ : ℕ) := (upChain k M κ).comp (handL M G)
abbrev koFlat (κ : ℕ) := Forgery.flat (koChain k M κ) id fun s =>
  upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set
end

theorem up_chain (P : UpPrices) {s₁ s₂ s₃ s₄ s₅ s₆ : ℕ} (W : WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : VaultCert k true s₂ P.vault)
    (A : RelayCert k s₃ P.relay P.relayStart P.relaySeat) (S : SimCert k s₄ P.sim P.simEnd) (B : OneCert k s₅ P.one P.oneEnd)
    (C : CoreCert k s₆ P.inner P.innerEnd) (O : OraRoutes k P.ora) (F : EvenRoutes k P.whole P.head) {M κ : ℕ} (hM : M < 2 ^ 256)
    (hκ : κ < G.maxKeys) : ∃ Y : Reduction, Y.size ≤ s₁ + 3 * (s₂ + s₃ + s₄ + s₅ + s₆) + 2 ^ 24 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ g₀ [Tolls E g₀] g ζ, far β g₀ ≤ g → near g₀ ≤ ζ → ∀ (low : Lins) u, ∃ R,
      let C (R) (i : _root_.Cost.Rep (Shared.Gauss.Key × Mat)) := Upper E δ β Y (upChain k M κ) (ontoPort E (askPort β (low.at π g ζ)) 64 upAt upOf) R (sized β) i
        (claimed β) ((P.move low).at π g ζ + P.square * β * β) ((G.n + 1) * (P.seat low).at π g ζ + (P.start low).at π g ζ)
        ((P.last low).at π g ζ + u) u
      C R (fun A w => w = _root_.Cost.Data.code A) ∧ (∀ j s t, R j s t → (∃ i ≤ 2 ^ 19 * (M + 2),
        namesAt (2 ^ 19 * (M + 2) + 1).size i s.1.1.1.2.2.named (names (shelfOf t)) ∧
        streamsAt (35784 * M) s.1.1.1.2.2.held (streams (shelfOf t))) ∧ t.snd.snd.fst = _root_.Cost.Data.code (rhoOf s.2.2.2.1, s.2.2.1)) ∧
      ∀ a b, ∃ R', C R' never ∧
        ∀ j s t, R' j s t ↔ R j s t ∧ Since 520 a (names (shelfOf t)) ∧ Since 25600 b (streams (shelfOf t)) := by
  obtain ⟨M₁, z₁, W⟩ := W
  obtain ⟨M₂, z₂, V⟩ := V
  obtain ⟨M₃, z₃, A⟩ := A
  obtain ⟨M₄, z₄, S⟩ := S
  obtain ⟨M₅, z₅, B⟩ := B κ hκ
  obtain ⟨M₆, z₆, C⟩ := C
  obtain ⟨cO, O, zO⟩ := O
  obtain ⟨cF, F, zF⟩ := F
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 19 * (M + 2) < 2 ^ 290 := by omega
  have n₄ : 2 ^ 14 * (M + 2) < 2 ^ 290 := by omega
  have n₅ : 2 ^ 20 * (M + 2) < 2 ^ 290 := by omega
  have n₆ : 2 ^ 21 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨Programs.below (Programs.below (Programs.below (Programs.below (Programs.below (M₁.limited' M no_real.code) M₂)
    ((Programs.pieces M₃ (resends_move k).code cF).limited' (2 ^ 19 * (M + 2)) no_beneath.code))
    (M₄.limited' (2 ^ 14 * (M + 2)) no_move.code)) (M₅.limited' (2 ^ 20 * (M + 2)) no_box.code))
    ((Programs.pieces M₆ (resends_ask k).code cO).limited' (2 ^ 21 * (M + 2)) no_box.code), ?_, fun E β π l δ D g₀ tl g ζ hg hζ low u => ?_⟩
  · have a₁ := size_cap (M := M₁) n₁ ((Sized.out (c := no_real.code)).trans (by norm_num))
    have a₃ := size_cap (M := Programs.pieces M₃ (resends_move k).code cF) n₃ (Sized.out (c := no_beneath.code))
    have a₄ := size_cap (M := M₄) n₄ (Sized.out (c := no_move.code))
    have a₅ := size_cap (M := M₅) n₅ ((Sized.out (c := no_box.code)).trans (by norm_num))
    have a₆ := size_cap (M := Programs.pieces M₆ (resends_ask k).code cO) n₆ ((Sized.out (c := no_box.code)).trans (by norm_num))
    have b₃ := size_cut (M := M₃) ((Sized.out (c := (resends_move k).code)).trans (by norm_num)) zF
    have b₆ := size_cut (M := M₆) ((Sized.out (c := (resends_ask k).code)).trans (by norm_num)) zO
    have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (Programs.below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
    exact (step (step (step (step (step le_rfl))))).trans (by omega)
  have big := l.large
  obtain ⟨ψ₇, d₇⟩ : ∃ φ, low.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₆, e₆⟩ : ∃ φ, (P.underInner low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₆, d₆⟩ : ∃ φ, (P.overInner low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₅, d₅⟩ : ∃ φ, (P.overOne low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₄, d₄⟩ : ∃ φ, (P.overSim low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₃, e₃⟩ : ∃ φ, (P.underRelay low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₃, d₃⟩ : ∃ φ, (P.overRelay low).at π g ζ = φ := ⟨_, rfl⟩
  have f₆ : ψ₇.move + 2 ^ 29 + 8 * π ≤ φ₆.move ∧ ψ₇.ora + 2 ^ 29 + 8 * π + P.ora.at π g ζ ≤ φ₆.ora := by
    simp only [← d₇, ← e₆, UpPrices.underInner, Lins.at, Lin.add_at, Lin.plus_at]; omega
  have g₆ : ψ₆ = (P.inner.at π φ₆).up := by rw [← d₆, ← e₆, UpPrices.overInner, Lins.up_at, Prices4.on_at]
  have g₅ : ψ₅ = (P.one.at π ψ₆).up := by rw [← d₅, ← d₆, UpPrices.overOne, Lins.up_at, Prices4.on_at]
  have g₄ : ψ₄ = (P.sim.at π ψ₅).up := by rw [← d₄, ← d₅, UpPrices.overSim, Lins.up_at, Prices4.on_at]
  have f₃ : ψ₄.move + 2 ^ 46 + 32 * π ≤ φ₃.move ∧ P.whole.at π g ζ ≤ φ₃.sec ∧
      ψ₄.ora + 2 ^ 29 + 8 * π + P.head.at π g ζ ≤ φ₃.ora := by
    simp only [← d₄, ← e₃, UpPrices.underRelay, Lins.at, Lin.add_at, Lin.plus_at]; omega
  have g₃ : ψ₃ = (P.relay.at π φ₃).up := by rw [← d₃, ← e₃, UpPrices.overRelay, Lins.up_at, Prices4.on_at]
  have h₁ : max (P.wire.at π (P.vault.vault π ψ₃)) (P.wire'.at π (P.vault.vault π ψ₃)) + lift + 200 ≤ (P.move low).at π g ζ := by
    have := Price.vault_max P.wire P.wire' P.vault (P.overRelay low) π g ζ
    rw [d₃] at this
    simp only [UpPrices.move, Lin.add_at]; omega
  obtain ⟨a₆, b₆⟩ : ∃ n, P.innerEnd.at π φ₆ = n := ⟨_, rfl⟩
  obtain ⟨a₅, b₅⟩ : ∃ n, P.oneEnd.at π ψ₆ = n := ⟨_, rfl⟩
  obtain ⟨a₄, b₄⟩ : ∃ n, P.simEnd.at π ψ₅ = n := ⟨_, rfl⟩
  have h₂ : a₆ + a₅ + a₄ + 2000 ≤ (P.last low).at π g ζ := by
    simp only [← b₆, ← b₅, ← b₄, ← e₆, ← d₆, ← d₅, UpPrices.last, Lin.add_at, Lin.plus_at, Price.on_at]; omega
  have h₃ : P.relaySeat.at π φ₃ * G.n + (P.wireSeat + π) * (G.n + 1) ≤ (G.n + 1) * (P.seat low).at π g ζ := by
    simp only [← e₃, UpPrices.seat, Lin.add_at, Price.on_at, Nat.mul_add, Nat.add_mul, Nat.mul_comm G.n, Nat.one_mul]; omega
  have h₄ : (P.last low).at π g ζ + P.relayStart.at π φ₃ ≤ (P.start low).at π g ζ := by
    simp only [← e₃, UpPrices.start, Lin.plus_at, Price.on_at]; omega
  rw [d₇]
  clear d₇ e₆ d₆ d₅ d₄ e₃ d₃
  obtain ⟨R₆, C, c₆⟩ := C E β π δ (fun _ => D) φ₆ _ u n₆
  obtain ⟨R₅, B⟩ := B E β π δ (fun _ => D) ψ₆ _ (a₆ + u + 14) n₅
  obtain ⟨R₄, S⟩ := S E β π δ (fun _ => D) ψ₅ _ (a₅ + a₆ + u + 20) n₄
  obtain ⟨R₃, A, c₃, A₂⟩ := A E β π δ nofun φ₃ _ (a₄ + a₅ + a₆ + u + 26) n₃ Win (sized β)
  obtain ⟨R₂, V⟩ := V E β π δ nofun ψ₃ 0 (a₄ + a₅ + a₆ + u + 56) (by norm_num) Win (sized β)
  obtain ⟨R₁, W⟩ := W E β π δ nofun (P.vault.vault π ψ₃) _ (a₄ + a₅ + a₆ + u + 72) n₁ Win (sized β)
  rw [b₆] at C
  rw [b₅] at B
  rw [b₄] at S
  have C₀ := CertTo.split (L := coreFor G.caps) (route := oraWay) (ν := Piece.law) (U := askPort β ψ₇) C
    ((resends_ask k).spec E β π φ₆ (askPort β ψ₇).fee fun x => by simp only [askPort, port]; split_ifs <;> omega)
    (O E β π g₀ g ζ hg (fun _ => hζ) _ (by omega))
  have C' := Programs.counted (U := boxPort β ψ₆) (d := noBox) (fee := fun x => (boxPort β (P.inner.at π φ₆)).fee x + 8) C₀ n₆
    (no_box.spec E β _) fun x => by rw [g₆]; exact box_up β _ x
  have B' := Programs.counted (U := boxPort β ψ₅) (d := noBox) (fee := (boxPort β (P.one.at π ψ₆)).fee) B n₅ (no_box.spec E β _) fun x => by
    rw [g₅]; exact le_trans (by omega) (box_up β _ x)
  have S' := Programs.counted (U := movePort β ψ₄) (d := noMove) (fee := moveFee (P.sim.at π ψ₅)) S n₄ (no_move.spec G E β _) fun x => by
    rw [g₄]; exact le_trans (by omega) (move_up _ x)
  have lower {S i i'} (A : CertTo' E δ M₃ Beneath.isOra (2 ^ 19 * (M + 2)) (Programs.marked (relay' k Win) heavier)
      (beneathPort β (P.relay.at π φ₃) true) (asking (movePort β φ₃) (evenPort β φ₃.sec φ₃.ora)) S i (sized β) i' (sized β)
      (P.relayStart.at π φ₃ + P.relaySeat.at π φ₃ * G.n) (fun _ => a₄ + a₅ + a₆ + u + 26 + 16) fun _ => a₄ + a₅ + a₆ + u + 26) :=
    Programs.counted (U := beneathPort β ψ₃ true) (d := noBeneath) (fee := fun x => (beneathPort β (P.relay.at π φ₃) true).fee x + 8)
      (CertTo.split (L := Programs.marked (relay' k Win) heavier) (V' := Forgery.Parts (Fun ⊕ Place)) (route := evenWay) (ν := fun z => Part.law z.2)
        (U := movePort β ψ₄) A ((resends_move k).spec E β π φ₃ (moveFee ψ₄) fun x => by
          rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [moveFee] <;> omega) (F E β π g₀ g ζ hg (fun _ => hζ) _ _ f₃.2.1 (by omega)))
      n₃ (no_beneath.spec G E β _ true) fun x => by rw [g₃]; exact beneath_up β _ true x
  obtain ⟨f, hf⟩ : ∃ f, f = max (P.wire.at π (P.vault.vault π ψ₃)) (P.wire'.at π (P.vault.vault π ψ₃)) + P.square * β * β + lift := ⟨_, rfl⟩
  have W' : Upper E δ β _ _ _ _ (sized β) _ _ f _ _ _ := Programs.counted (U := realPort β ⟨f, 0, 0, 0⟩) (d := noReal)
    (fee := fun _ => max (P.wire.at π (P.vault.vault π ψ₃)) (P.wire'.at π (P.vault.vault π ψ₃)) + P.square * β * β) W n₁ (no_real.spec G E β _) fun x => by
      simp only [realPort, hf, lift]; omega
  have U := (((Room.stocked l.ok.1 ((W'.below V port_tagged (by omega)).below (lower A) port_tagged (by omega)) (·.2.count)
    Room.relay_starts Room.relay_counts).below S' port_tagged (by omega)).below B'
    port_tagged (by omega)).below C' port_tagged (by omega)
  have e : joint (joint (joint (joint (joint nil nil) fun z : (Fun ⊕ Place) × Forgery.Part => partOf z.2) nil) nil) pieceOf = upOf := by
    funext z; rcases z with ((((z | z) | z) | z) | z) | z <;> rfl
  refine ⟨_, (U.more (by omega) (by omega) (by omega)).at ?_, ?_, fun a b => ?_⟩
  · rw [← e]; rfl
  · rintro j s t ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨⟨_, _, -, -, h₃⟩, r⟩, -⟩, -⟩, h₆⟩
    have ⟨a, ⟨⟨m, b, d⟩, e⟩, g⟩ := c₃ _ _ _ _ h₃.1 h₃.2.2
    exact ⟨⟨_, h₃.1, a, ⟨⟨m, b.trans r.count, d⟩, e⟩, g⟩, c₆ _ _ _ _ h₆.2.2⟩
  have U' := (((Room.stocked l.ok.1 ((W'.below V port_tagged (by omega)).below (lower ((A₂ a b).void hostKeys)) port_tagged (by omega))
    (·.2.count) Room.relay_starts Room.relay_counts).below
    (S'.void never) port_tagged (by omega)).below (B'.void never) port_tagged (by omega)).below (C'.void never) port_tagged (by omega)
  refine ⟨_, (U'.more (by omega) (by omega) (by omega)).at ?_, fun j s t => ⟨?_, ?_⟩⟩
  · rw [← e]; rfl
  · rintro ⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h, h'⟩, r⟩, h₄⟩, h₅⟩, h₆⟩
    exact ⟨⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h⟩, r⟩, h₄⟩, h₅⟩, h₆⟩, h'⟩
  · rintro ⟨⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h⟩, r⟩, h₄⟩, h₅⟩, h₆⟩, h'⟩
    exact ⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h, h'⟩, r⟩, h₄⟩, h₅⟩, h₆⟩

attribute [local irreducible] Common.Sends
open MoulinHelped.Counted.Programs.Flat (comp_run step_comp top_same pieces_limit marked_limit askVal sim_ora one_ora)
variable {k} {M κ : ℕ}
theorem sends_for (C) {D : Caller} (h : Common.Sends MoulinMajority.IdealSigner.Call.isOra D (2 ^ 21 * (M + 2))) :
    Common.Sends Ask.isOra ((coreFor C).run D) (2 ^ 22 * (M + 2)) := by
  have b := (MoulinMajority.Reduction.profiles C).2.2.2.1
  have s : (coreFor C).Steps MoulinMajority.IdealSigner.Call.isOra (onBelow (!Ask.isOra ·)) (fun _ => True) 1 :=
    ⟨fun _ _ _ => trivial, b.host, b.last⟩
  exact sends_more (Top.sends_on tools (L := coreFor C) ⟨(reads_core C).host, (reads_core C).weigh⟩ s h) (by omega)
theorem up_same (ok : k.Ok) (κ : ℕ) {B : ByteAdversary G Win} (h : Common.Sends ByteMove.isOra B M) :
    Common.Sends Ask.isOra ((coreFor G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B)))) (2 ^ 22 * (M + 2)) ∧ ∀ i,
    Same ((coreFor G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B))) i) ((upChain k M κ).run B i) := by
  rw [show reduced (k := k) B = _ from (comp_run _ _ _).trans (comp_run _ _ _)]
  have m := sends_move ok h
  have a := step_comp (L₁ := Forgery.relayL k M) (top_same true h) fun i => Flat.both (fun σ g s => (relay_law k Win _ σ g s).symm)
    (marked_limit (L := relay' k Win) (cut := evenWay) Laws.pieces_even (Laws.relay_light k) Laws.cut_even (sends_relay ok h) i)
  have b := step_comp (L := simulator G) (L₁ := simL M G) a (by rw [← masked_same]; exact limit_same m)
  have c := step_comp (L₁ := oneL M G κ) b (limit_same (sends_box m))
  exact ⟨sends_for _ (sends_one _ κ (sends_box m)),
    step_comp (L₁ := innerL M G) c (pieces_limit (L := coreFor G.caps) Laws.pieces_ora (sends_one _ κ (sends_box m)))⟩
section
variable {A'' : (x : MoulinMajority.Reduction.Ask) → x.Reply → Prop}
theorem inner_tie {s F} (rid ω) : Programs.Yields (innerL M G) s A'' F (.ora (.tie rid ω)) (Laws.oraVal F (.tie rid ω)) :=
  .limited rfl (.split (Laws.worth_ora F) (Returns.own .ret))
theorem inner_a {s F} (rho) : Programs.Yields (innerL M G) s A'' F (.ora (.a rho)) (if rho = rhoOf s.2.2.1 then s.2.1 else F (.a rho)) := by
  refine .limited rfl (.split (Laws.worth_ora F) ?_)
  change Returns _ _ (if rho = rhoOf s.2.2.1 then _ else _) _
  exact Returns.ite (·, s.2) .ret (.own .ret)
end
set_option maxHeartbeats 800000 in
theorem up_h (y : Bytes) (s : (upChain k M κ).σ) :
    (upChain k M κ).host (.ora (.h y)) s = .ask (.inl (.hashCall y)) fun o => .ret (o, s) := rfl
theorem ko_twin : ∀ z s, Twin ((Call.read z).serve (koChain k M κ).host s) ((koFlat k M κ).host z s) := by
  refine Laws.flat_twin (fun y s => .inl ?_) fun s F => Laws.answers_gives (fun z => F (.inl (.inr z)))
    (askVal s.1.1.1.1.2.2 (Laws.evenVal fun z => F (.inl (.inl (.inl (.inl (.inr z)))))))
    (fun rho => ⟨_, .comp (.comp (.comp (.comp (.comp (.comp (top_ora (Laws.relay_ora (sim_ora (one_ora (inner_a rho)))))))))), ?_⟩)
    (fun f => .comp (.comp (.comp (.comp (.comp (.comp (top_fn (fun _ _ => Laws.relay_ora (sim_ora (one_ora (inner_tie _ _)))) (Laws.relay_ask f))))))))
    (fun _ => .own .ret) (Laws.shelved_gives _ _ fun _ => .own .ret) (fun _ => .own .ret)
    fun key w y p h => Returns.of_eq (Laws.part_streamAt (fun z => F (.inl (.inl (.inl (.inl (.inr z)))))) _ p h).symm (.own .ret)
  · have hh : right ((handL M G).host (.hashCall y) s.2) = (·, s.2) <$> (s.2.2.set y).elim
        (call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) pure := by
      change right (_ <$> Moulin.Proof.Chain.upper (_ <$> (s.2.2.set y).elim _ _)) = _
      cases s.2.2.set y <;> rfl
    refine (Sim.bind_ret _).trans ?_
    change _ <$> ((upChain k M κ).host (.ora (.h y)) s.1).serve _ s.2 = _
    rw [up_h]
    change _ <$> Prog.bind (right ((handL M G).host (.hashCall y) s.2)) _ = _
    erw [hh]
    exact (bind_bind _ _ _).trans (bind_bind _ _ _)
  · exact Returns.ite id .ret (.own .ret)
def caller (k : Kit G) (κ : ℕ) (A : Forgery.Adversary G Win) : Caller :=
  (oneKey G.caps κ).run ((simulator G).run (reduced (k := k) ((Forgery.plain Win).run A)))
theorem forger_run (C) (B : Caller) (i) : forger C B i = (handing C).run ((coreFor C).run B) i := (KeyOnly.forger_eq ..).symm
theorem ko_same (ok : k.Ok) (κ : ℕ) {A : Forgery.Adversary G Win} (h : Common.Sends Forgery.Call.isOra A M) (i) :
    Same (forger G.caps (caller k κ A) i) ((koFlat k M κ).run A i) := by
  have u := up_same ok κ (Laws.sends h)
  have v := step_comp (L := handing G.caps) (L₁ := handL M G) u.2 (limit_same u.1) i
  rw [forger_run]
  exact Flat.both v (Laws.flat_same ko_twin A rfl)
theorem koAt_law (E : Library) (β π : ℕ) [L : Lends E G k β π] (z : UpZ ⊕ Empty) :
    (E.law (sisAt z).1 (sisAt z).2).map (sisOf z) = (koFlat k M κ).ν z := by
  rcases z with (((((e | e) | z) | e) | e) | z) | e
  exacts [e.elim, e.elim, Laws.even_law k E β π z, e.elim, e.elim, Laws.piece_law k E β π z, e.elim]
end MoulinHelped.Counted.KeyOnly
