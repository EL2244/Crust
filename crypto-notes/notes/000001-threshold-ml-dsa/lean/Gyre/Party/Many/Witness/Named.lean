import Gyre.Party.Many.Witness.Tame
import Gyre.Party.Witness.Honest
import Gyre.Party.Witness.WideSigns
/-! # Two facts on honest runs: a stored share has a name of 64 bytes, and some tape gives a signature -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Party.Witness (signed_some suite_true gives_at)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {st : Prop} {x : Task}

theorem Plain.drive (long : ∀ k b, (O.digest k b).length = 64) (prog : ∀ n s1 τ, Tame st (x.program H E n s1 τ)) {dec assemble} (me : ℕ → Identity) (i : ℕ) :
    ∀ n c (xs : ℕ → Member), Plain st O x (xs i) → Plain st O x ((drive O H E Ends dec assemble me n c xs).2.2 i)
  | 0, _, _, h => h
  | n + 1, c, xs, h => by
    have : Plain st O x ((round O H E Ends dec assemble me c xs).2.2 i) := by
      rcases round_member (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) me c xs i with e | ⟨b, hb, e⟩ <;> rw [e]
      exacts [h, h.clear.step long prog _ hb]
    rw [Party.drive]; split
    · next e => rw [e] at this; exact Plain.drive long prog me i n _ _ this
    · exact this
/-- A share that a member stores in a run of key generation has a name of 64 bytes. -/
theorem stored_named (long : ∀ k b, (O.digest k b).length = 64) (kind : x.kind = .keygen) {me link fresh held here c xs}
    (e : start O x me link fresh held here = some (c, xs)) {i} (hi : i ∈ here) {dec assemble n} :
    ∀ a ∈ ((drive O H E Ends dec assemble me n c xs).2.2 i).stored, a.1.sharing.name.length = 64 := fun a ha => by
  obtain ⟨z, hz, ez⟩ := Party.Witness.start_member e hi
  refine (Plain.drive (st := True) (Ends := Ends) (dec := dec) (assemble := assemble) long (fun _ _ τ => by
    simp only [Task.program, kind]; exact tame_keygen E τ) me i n c xs (ez ▸ plain_join hz)).elim (fun z => ?_) fun z => (z.stored a ha).2
  rw [z.2.2.2] at ha; cases ha
variable (H E)
attribute [local irreducible] Circuit.finish Circuit.prepare Band.Circuit.finish Band.Circuit.prepare Band.Engine.atLeast in
/-- For each width, key and message, one attempt on some tape gives a signature, under each name of the sharing. -/
theorem tape_signs (w : Bool) (k : Circuit.KeyDraw) (M : Bytes) : ∃ τ : ℕ → Fq, ∀ (x : Task) (s : Sharing), x.wide = w → s.rho = k.2.2 →
    s.t = image (E k.2.2) k.key → ∃ r σ w1, (x.suite.prepare (E s.rho) fun i => τ i).run.2 = some r ∧ signed H E x.suite s k.material.s1 M r = some (σ, w1) := by
  have back {n} (τ : Fin n → Fq) : (fun i : Fin n => Circuit.nth τ i) = τ := funext fun i => dif_pos i.2
  cases w
  · obtain ⟨τ, r, σ, h1, -, h2, -⟩ := Circuit.Witness.signs_somewhere H (E k.2.2) k (muOf H E ⟨k.2.2, image (E k.2.2) k.key, []⟩ M)
    refine ⟨Circuit.nth τ, fun x s hx e1 e2 => ?_⟩
    obtain ⟨_, _, nm⟩ := s
    dsimp only at e1 e2
    subst e1 e2
    rw [show x.suite = Engine.gyre from if_neg (by simp [hx])]
    obtain ⟨w1, hw⟩ := signed_some H E (Γ := Engine.gyre) (s := ⟨k.2.2, image (E k.2.2) k.key, nm⟩) (s1 := k.material.s1) (m := M) (r := r)
      (show Gives (Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2)
    exact ⟨r, σ, w1, (congrArg (fun τ => (Circuit.prepare (E k.2.2) τ).run.2) (back τ)).trans h1, hw⟩
  · obtain ⟨τ, r, σ, h1, h2⟩ := Band.Circuit.Witness.signs_somewhere H (E k.2.2) k (muOf H E ⟨k.2.2, image (E k.2.2) k.key, []⟩ M)
    refine ⟨Circuit.nth τ, fun x s hx e1 e2 => ?_⟩
    obtain ⟨_, _, nm⟩ := s
    dsimp only at e1 e2
    subst e1 e2
    rw [suite_true x hx]
    obtain ⟨w1, hw⟩ := signed_some H E (Γ := Band.Engine.band) (s := ⟨k.2.2, image (E k.2.2) k.key, nm⟩) (s1 := k.material.s1) (m := M) (r := r)
      (gives_at (n := 3) (show Gives (Band.Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2))
    exact ⟨r, σ, w1, (congrArg (fun τ => (Band.Circuit.prepare (E k.2.2) τ).run.2) (back τ)).trans h1, hw⟩
theorem suite_len (x : Task) : x.suite.len ≤ 155759 := suite_ind (P := (·.len ≤ 155759)) x (fun _ => le_rfl) fun _ => by decide
end Gyre.Party.Many.Witness
