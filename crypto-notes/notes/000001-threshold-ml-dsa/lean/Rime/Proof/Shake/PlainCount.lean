import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Shake.FullPassBase
import Rime.Proof.Shake.SwingMove
import Rime.Witness.Live.KeyEval
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Plain
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Bound Rime.Shake.Swing Rime.Shake.Passing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
theorem serve_few {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {c : Q' → Bool} {h : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {k : ℕ} (hh : ∀ x s, ok x → Law.Calls c (h x s) k) {p : Prog Q R β} :
    ∀ {m s}, Swing.Asks ok p → Law.Calls (fun _ => true) p m → Law.Calls c (p.serve h s) (k * m) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw p f ih => exact fun a u y hy => ih y (a y) (u y hy)
  | ask x f ih =>
    intro m s a u
    refine calls_le (p := h x s) (hh x s a.1) (fun r => ih r.1 (a.2 r.1) (u.2 r.1)) ?_
    obtain ⟨m', e⟩ := Nat.exists_eq_add_of_le u.1
    rw [e, Nat.add_sub_cancel_left, Nat.mul_add]; simp
def Sending {W : World ρ.n} {O : Type} (x : (O ⊕ Send ρ W) ⊕ _root_.Empty) : Prop := ∃ y, x = .inl (.inr y)
theorem relay_two {W : World ρ.n} {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (L : Links) :
    Swing.Asks Sending (Model.relay (Rep := Rep) y L) ∧ Law.Calls (fun _ => true) (Model.relay (Rep := Rep) y L) 2 := by
  have one {γ : Type} (x : Send ρ W) (f : x.Reply → γ) : Swing.Asks Sending (f <$> send (Rep := Rep) x) ∧
      Law.Calls (fun _ => true) (f <$> send (Rep := Rep) x) 2 := ⟨⟨⟨_, rfl⟩, fun _ => trivial⟩, (one_le_two : 1 ≤ 2), fun _ => trivial⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩
  · rw [Model.relay]; split_ifs; exacts [one .., ⟨trivial, trivial⟩]
  iterate 3 exact one ..
  · exact ⟨fun _ => (one _ _).1, fun _ _ => (one _ _).2⟩
  · exact ⟨⟨⟨_, rfl⟩, fun _ => trivial⟩, (one_le_two : 1 ≤ 2), fun _ => trivial⟩
  · rw [Model.relay]; split
    · refine ⟨⟨⟨_, rfl⟩, fun r => ?_⟩, (one_le_two : 1 ≤ 2), fun r => ?_⟩
      · cases r; exacts [trivial, ⟨⟨_, rfl⟩, fun _ => trivial⟩]
      · cases r; exacts [trivial, ⟨(le_rfl : 1 ≤ 1), fun _ => trivial⟩]
    · exact ⟨trivial, trivial⟩
  all_goals rw [Model.relay]; split; exacts [one .., ⟨trivial, trivial⟩]
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) {d : Hash ⊕ Rime.Signed × Key → Bool} {b : Bool}
  (hd : ∀ z, d (.inl z) = b)
theorem text_few (z : Ora (signer ρ (marked W₀ lab σ))) : Law.Calls (fun _ => true) (text C z) 30 := by
  rcases z with x | rho | x | x
  case a =>
    rw [text, show C.text (.a rho) = call (Whole.Hash.a rho) from rfl, via_call]
    rw [reads, Wide.expandA]
    refine Law.calls_mono (calls_each (k := 6) (n := 5 * 1) fun _ => calls_each (k := 5) (n := 1) fun _ => ?_) (by norm_num)
    exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨(by decide : 1 ≤ 30), fun _ => trivial⟩
include hd
theorem asked_few {p : Code C.L α} {n} (u : Law.Calls (fun _ => true) p n) : Law.Calls (onBelow d) (asked C p) (b.toNat * n) :=
  calls_into (c := onBelow d) (r := fun z => (.ask (.inl (.inl z)) .ret : Solving C _))
    (fun z => ⟨(congrArg Bool.toNat (hd z)).le, fun _ => trivial⟩) u
theorem pull_few (z : Ora (signer ρ (marked W₀ lab σ))) (u) (e : u = pull C z) : Law.Calls (onBelow d) u (b.toNat * 30) := by
  unfold pull at e
  split_ifs at e <;> subst e
  exacts [asked_few C hd (text_few C z), ⟨Nat.zero_le _, fun _ => trivial⟩]
theorem read_few (g : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ))) → Solving C
      (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (Keygen.Below (signer ρ (marked W₀ lab σ))) c))
    (a : ∀ c, ∃ r, g (.inl c) = .ret r) (e : ∀ z, g (.inr (.inl z)) = pull C z) (f : ∀ c, g (.inr (.inr c)) = .ask (.inr (.inr c)) .ret)
    {p : Shell.Full (signer ρ (marked W₀ lab σ)) α} {n} (u : Law.Calls (Sum.elim (fun _ => false) fun _ => true) p n) :
    Law.Calls (onBelow d) (p.via g) (b.toNat * 30 * n) := by
  refine calls_via u fun c => ?_
  rcases c with c | z | c
  · obtain ⟨r, h⟩ := a c; rw [h]; trivial
  · exact Law.calls_mono (pull_few C hd z _ (e z)) (mul_one _).ge
  · rw [f]; exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem route_few {p : Shell.Full (signer ρ (marked W₀ lab σ)) α} {n} (u : Law.Calls (Sum.elim (fun _ => false) fun _ => true) p n) :
    Law.Calls (onBelow d) (p.via (shift (shift (shift (shift (route C use)))))) (b.toNat * 30 * n) := by
  refine read_few C hd _ (fun ⟨_, _, _⟩ => ⟨_, rfl⟩) (fun z => ?_) (fun _ => rfl) u
  have e : route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold route; exact h
  simp only [shift]; exact e
variable {k : ℕ} (st : (Shell.toEuf (signer ρ (marked W₀ lab σ))).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) k)
include st
theorem host_few (y : Model.Move ρ (marked W₀ lab σ)) (s : (chain C use).σ) :
    Law.Calls (onBelow d) (((chain C use).host (.inr y) s).via (route C use)) (b.toNat * 30 * k * 2) := by
  have two := relay_two (Rep := (bytes C true).Rep) y s.1
  refine (congrArg (Law.Calls (onBelow d) · _) ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))).mpr
    (Law.calls_map.2 (serve_few (ok := Sending) (fun x t o => ?_) two.1 two.2))
  obtain ⟨x, rfl⟩ := o
  have e : ((rest C use).inner Nothing (.inl (.inr x)) t).via (route C use) = (fun r => (r.1, (), (), Swing.kept x r.1 t.2.2.1, r.2)) <$>
      (Shell.serve x.call t.2.2.2).via (shift (shift (shift (shift (route C use))))) := by
    refine (via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_)
    refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ x.call
      (fun r => (r, Swing.kept x r t.2.2.1)) (by cases x <;> rfl))))).trans ?_
    exact (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)
  exact (congrArg (Law.Calls (onBelow d) · _) e).mpr (Law.calls_map.2 (route_few C use hd
    (Law.calls_iff.2 ((st.host x.call _ (by cases x <;> exact Bool.false_ne_true) trivial).imp fun _ _ _ => trivial))))
theorem last_few (f : Model.Output ρ (marked W₀ lab σ)) (s : (chain C use).σ) :
    Law.Calls (onBelow d) (((chain C use).last f s).via (route C use)) (b.toNat * 30 * k) := by
  have e (p : Shell.Full (signer ρ (marked W₀ lab σ)) (Option (Shell.Forged (setting ρ (marked W₀ lab σ))))) :
      (right (right (right (right p)))).via (route C use) = p.via (shift (shift (shift (shift (route C use))))) :=
    (via_right ..).trans ((via_right ..).trans ((via_right ..).trans (via_right ..)))
  have : ((chain C use).last f s).via (route C use) =
      (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (shift (shift (shift (shift (route C use))))) := by
    cases use <;> exact e _
  exact (congrArg (Law.Calls (onBelow d) · _) this).mpr (route_few C use hd (st.last _ _ trivial))
end Rime.Shake.Plain
