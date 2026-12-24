import MoulinHelped.Counted.Proof.KeyOnly.Cert
import MoulinHelped.Counted.Proof.Programs.BoxOne
/-! # The layers for one key and for key generation, with no setup -/
open Common Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Below
open Classical Shared.Games Cost.Val MoulinHelped.Counted.Programs MoulinMajority.Reduction MoulinHelped.KeyOnly
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Box
variable (C : Moulin.Proof.Box.Caps)

/-- One program of at most s symbols meets the claim at all libraries and prices, where the caps C are bounded. -/
def Every (s : ℕ) (claim : Reduction → (E : Library) → (β π : ℕ) → ENNReal → Fees → (N u : ℕ) → Prop) : Prop :=
  ∃ M : Reduction, M.size ≤ s ∧ ∀ [Bounded C] (E : Library) [Dice E] [Flips E] β π δ [Gauss E δ π], 2 ^ 20 ≤ β → β ≤ π →
    ∀ φ N u, N < 2 ^ 290 → claim M E β π δ φ N u
theorem oneCert (r : ℕ) (hr : r < C.keys) : Every C (2 ^ 22) fun M E β π δ φ N u => ∃ S,
    CertTo' E δ M MoulinMajority.IdealSigner.Call.isOra N (oneKey C r) (boxPort β (onePrices.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
      (oneLast.at π φ) (fun _ => oneLast.at π φ + u) fun _ => u := by
  refine ⟨⟨.num 0, .comp (.comp .ask (.pair (.num 0) .snd)) (.pair .snd (.comp .snd .fst)), (host_one C r).code,
    .comp (last_one r).code .fst⟩, ?_, fun E _ _ β π δ _ _ _ φ N u _ => ?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have : Fact (r ≤ 2 ^ 260) := ⟨hr.le.trans Bounded.keys⟩
  refine ⟨fun _ _ => ring, fun _ w _ => ?_, ?_, fun _ _ x v y t k ho p p' => ?_, fun _ _ x w y t k p _ => ?_⟩
  · exact .ret ⟨trivial, 0, ⟨⟨rfl, by simp [ringParts]⟩, fun _ => get_zero _⟩, by simp [Price.at]⟩
  · rintro _ _ (z | _ | _) s y t _ ho ⟨_, e, p, -⟩ p' <;> try cases ho
    obtain rfl := Sum.inl.inj e
    refine ((askBelow (E := E) (δ := 0) (φ := φ) (t := t) p.2).after (v := pair s t) (c' := .pair .snd (.comp .snd .fst)) rfl).out.left
      (·, y) fun _ _ _ g => ⟨g.1, rfl, g.2.trans ?_⟩
    change _ ≤ Price.at _ π φ; simp only [Price.at, big]; omega
  · refine ((host_one C r).spec E δ π β φ _ x y v t ho p p').out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, ?_⟩
    have := g.2
    simp only [boxPort, port, if_neg ho, Prices4.at, Price.at]; omega
  · exact (Chain.Ex.done (J := onePort E β φ) (δ := δ) ((last_one r).spec E β x w p).inRound).out.mono fun _ _ _ g =>
      ⟨g.1, by have := g.2; simp only [Price.at]; omega⟩
/-- The certificate of the layer that simulates key generation, with a given first step. -/
def Core {I : Type} [Data I] (first : I → Prog _ (Two MoulinMajority.Reduction.Ask.Reply Box.Ora.Ans) (Unit × Kept)) (e : Price) : Prop := Every C (2 ^ 17) fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M MoulinMajority.IdealSigner.Call.isOra N { keyFree C with first := first } (boxPort β (innerPrices.at π φ))
    (asking (askPort β φ) (oraPort β φ.ora)) S any (output β) (fun i w => w = code i) (claimed β) (e.at π φ) (fun _ => e.at π φ + u) (fun _ => u) ∧
  ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1)
theorem core {I : Type} [Data I] {first : (C : Moulin.Proof.Box.Caps) → I → Prog _ (Two MoulinMajority.Reduction.Ask.Reply Box.Ora.Ans) (Unit × Kept)} {s n a : ℕ} (h : Made s fun c =>
    ∀ (E : Library) [Dice E] δ b φ C (i : I), Cost.Ex E δ (corePort b φ) (code i) (first C i) (Cost.both any Box.kept) c n)
    (hs : s ≤ 2 ^ 15 + 2 ^ 12) (ha : n ≤ a ∧ 2 ^ 20 ≤ a) : Core C (first C) ⟨a, 0, 0, 0, 0, 0⟩ := by
  refine ⟨⟨h.code, ansCode, host_made.code, .comp claim_made.code .fst⟩, ?_, fun E _ _ β π δ _ _ _ φ N u _ =>
    ⟨fun _ _ => Box.kept, ⟨fun A w e => ?_, ?_, fun _ _ x v y t k ho p p' => ?_, fun _ _ x w y t k p _ => ?_⟩, fun _ _ x t h => h.1.1⟩⟩
  · have b : Sized ansCode _ := inferInstance
    have c : Sized host_made.code _ := inferInstance; have d : Sized (.comp claim_made.code .fst) _ := inferInstance
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h.choose_spec.2.trans hs) b.out) c.out) d.out).trans (by decide +kernel)
  · subst e
    exact (h.spec E δ β φ C A).out.mono fun _ _ _ g => ⟨trivial, 0, g.1.2, by have := g.2; simp only [Price.at]; omega⟩
  · rintro _ _ (z | _ | _) _ y t _ ho ⟨u, ⟨⟩, p, -⟩ p' <;> try cases ho
    obtain ⟨g, e, h⟩ := ans_ex (E := E) (δ := 0) (C := C) (φ := φ) p p'
    change Sim _ _ _ ((keyFree C).host _ _) _
    rw [e]
    exact h.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2.trans (by change _ ≤ Price.at _ π φ; simp only [Price.at]; omega)⟩
  · refine (host_made.spec E δ π β φ _ C x y v t ho p p').out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, ?_⟩
    have := g.2
    simp only [boxPort, port, if_neg ho, Prices4.at, Price.at]; omega
  · exact (Chain.Ex.done (J := corePort β φ) (δ := δ) (claim_made.spec E β x w p).inRound).out.mono fun _ _ _ g =>
      ⟨g.1, by have := g.2; simp only [Price.at]; omega⟩
theorem coreCert : Core C (coreFor C).first KeyOnly.coreLast := core C (first := fun C => (coreFor C).first) KeyOnly.start_made le_rfl (by norm_num)
theorem coreOfCert : Core C (keyFree C).first innerLast := core C (first := fun C => (keyFree C).first) start_made (by norm_num) (by norm_num)
end MoulinHelped.Counted.Below
