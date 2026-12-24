import MoulinHelped.Adaptive.Counted.Proof.LowerBox
/-! # The layers that play the attempts and give the output out, with no setup -/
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
open MoulinHelped.Counted.Programs.Key MoulinHelped.Counted.Forgery MoulinHelped.Counted.Forgery.Lattice
variable (C : Moulin.Proof.Box.Caps)

/-- The certificate of the simulated attempts with a first step and an output. The state holds the programmed points of H. -/
def Ends {I I' γ : Type} [Data I] [Data I'] (first : I' → I × Chain.State) (out : Chain.Claim → Chain.State → γ) (r : ℕ → Cost.Rep γ)
    (s : ℕ) (last : Price) : Prop := Every C s fun M E β π δ φ N u => ∃ S,
  let D (S) (i : Cost.Rep I) (i' : Cost.Rep I') := CertTo' E δ M MoulinMajority.Reduction.Ask.isOra N { solver C out with first := fun i => pure (first i) }
    (askPort β (prices.at π φ)) (atop E (hashTo (big β) φ.ora)) S i (claimed β) i' (r β) (2 ^ 26) (fun _ => last.at π φ + u) fun _ => u
  D S (fun A w => w = code A) (fun x w => w = code x) ∧ (∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t)) ∧
    ∀ a, D (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (cells t)) never never
theorem ends {I I' γ : Type} [Data I] [Data I'] {first : I' → I × Chain.State} {out : Chain.Claim → Chain.State → γ} {r : ℕ → Cost.Rep γ}
    {c c' : Code} {s a b : ℕ} (hs : c.size + c'.size + (2 ^ 21 + 2 ^ 12) ≤ s)
    (h : ∀ E i, Ev E (code i) (first i) (Cost.both (fun x w => w = code x) (state (Lattice.kept (num 0) 0))) c (2 ^ 26))
    (h' : ∀ E β j o s p t, claimed β o p → state (pre j) s t → Ev E (pair p t) (out o s) (r β) c' (a + b * β)) :
    Ends C first out r s ⟨a, b, 0, 0, 0, 0⟩ := by
  refine ⟨⟨c, viaCode ansCode (.num 0) (.comp .ask .snd), viaCode (host_key C).code (.num 0) (.comp .ask .snd), c'⟩, ?_,
    fun E _ _ β π δ _ _ l φ N u hN => ⟨fun j _ => state (Lattice.kept (num 0) j), ?_⟩⟩
  · have x : Sized (viaCode ansCode (.num 0) (.comp .ask .snd)) _ := inferInstance
    have y : Sized (viaCode (host_key C).code (.num 0) (.comp .ask .snd)) _ := inferInstance
    have := (Nat.add_le_add x.out y.out).trans (show _ ≤ 2 ^ 21 + 2 ^ 12 by decide +kernel)
    simp only [Cost.Reduction.size]; omega
  have : Capped C := ⟨Box.Bounded.blocks, Box.Bounded.opens⟩
  intro D
  suffices H : ∀ a, D (fun j _ => state (Lattice.kept a j)) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ h => h.1.2.1, fun a => state_since a ▸ H a⟩
    exact e ▸ (Ex.pure (h := h E i)).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j hj x v s t _ hx hc hs => ?_, fun j hj x v s t _ hx hc hs => ?_, fun j hj o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, hc, -⟩ := hc
    cases x with
    | hashCall y => exact (Key.through (hands_sis (B := big β) le_rfl) (ans_key (j := ⟨a, j, hj.trans_lt hN⟩) hc.2 hs)).out.mono fun y z g ⟨h, l⟩ =>
        ⟨h.1, h.2, by simp only [askPort, port, MoulinMajority.Reduction.Ask.isOra, if_true, Prices4.at, Price.at, big] at *; omega⟩
    | _ => cases hx
  · exact (Key.through (hands_sis (B := β + 2 ^ 14) (by unfold big; omega)) ((host_key C).spec E δ β π _ ⟨a, j, hj.trans hN⟩ _ x s v t hx hc hs)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [askPort, port, if_neg hx, Prices4.at, Price.at, most] at *; omega⟩
  · exact (Ex.pure (h := h' E β ⟨a, j, hj.trans_lt hN⟩ o s w t ha hs)).out.mono fun y z g ⟨h, l'⟩ =>
      ⟨h, by have := Nat.mul_le_mul_left b l; simp only [Price.at]; omega⟩
theorem handCert : Ends C (fun i : KeyOnly.Instance => (i.1, .start i.1.2 i.2)) (fun o _ => o.1.getD KeyOnly.blank) (fun β => sized (2 * β + 2 ^ 16))
    (2 ^ 22) ⟨2 ^ 26, 0, 0, 0, 0, 0⟩ :=
  have : Sized (quote (code KeyOnly.blank)) (2 ^ 16) := ⟨(size_quote _).trans_le KeyOnly.size_blank⟩
  ends C ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide +kernel))
    (fun E i => (KeyOnly.first_hand E i).le (by norm_num)) fun E β _ o _ p t h _ => (KeyOnly.ev_hand E β o p t h).le (by omega)
theorem found_made : Made (2 ^ 18) fun c => ∀ E β j (o : Chain.Claim) (s : Chain.State) p t, claimed β o p → state (pre j) s t →
    Ev E (pair p t) ((o.2.find? (Box.Finds s.A s.T ·)).getD 0) (fun x w => w = code x ∧ size x.1 ≤ 4 ∧ size x.2 ≤ 4) c (2 ^ 38 + 2 ^ 19 * β) := by
  have z : (code (0 : Pair)).size ≤ 2 ^ 14 := by decide +kernel
  apply Exists.intro; refine ⟨fun E β j o s p t hp ht => ?_, ?_⟩
  · have : Has (Cost.both (maybe (Cost.both (sized β) (sized β))) (many (pairs β) 1)) o p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    have h : Ev E (pair p t) (o.2.find? (Box.Finds s.A s.T ·)) (maybe (pairs β)) _ _ := inferInstance
    refine ((Ev.caseOption (r' := fun x w => w = code x) (·.getD 0) h ⟨_, _, run_quote E _ _, rfl, z⟩ fun y =>
      ((ev_snd y.ok.1).encoded.as fun _ g => g.1)).as fun _ g => ⟨g, ?_⟩).le (by norm_num [wd_eq, size_log']; omega)
    cases e : o.2.find? (Box.Finds s.A s.T ·) with
    | none => exact ⟨by decide +kernel, by decide +kernel⟩
    | some x => exact (of_decide_eq_true (List.find?_some (p := fun x => decide (Box.Finds s.A s.T x)) e)).1
  · have : Sized (quote (code (0 : Pair))) (2 ^ 14) := ⟨(size_quote _).trans_le z⟩
    exact Sized.out.trans (by decide +kernel)
theorem findCert : Ends C (fun i : Mat × Vec 6 Fq => (i.1, .start i.1 i.2)) (fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)
    (fun _ x w => w = code x ∧ size x.1 ≤ 4 ∧ size x.2 ≤ 4) (2 ^ 23) ⟨2 ^ 38, 2 ^ 19, 0, 0, 0, 0⟩ :=
  ends C ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide +kernel))
    (fun E i => (first_key.spec E i).le (by norm_num)) found_made.spec
end MoulinHelped.Counted.Below
